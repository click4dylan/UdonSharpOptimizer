/*
 * Unofficial UdonSharp Optimizer
 * Written by BlueAmulet
 */

using HarmonyLib;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using System;
using System.Collections.Generic;
using System.Reflection;
using System.Reflection.Emit;
using UdonSharp;
using UdonSharp.Compiler;
using UdonSharp.Compiler.Binder;
using UdonSharp.Compiler.Emit;
using UdonSharp.Compiler.Symbols;
using UnityEditor;
using UnityEngine;

namespace UdonSharpOptimizer
{
    // Integrates the Optimizer with UdonSharp
    [InitializeOnLoad]
    internal static class OptimizerInject
    {
        private const string HARMONY_ID = "BlueAmulet.USOptimizer.UdonSharpPatch";
        private static readonly Harmony Harmony = new Harmony(HARMONY_ID);

        private static readonly MethodInfo optimizerInject = AccessTools.Method(typeof(OptimizerInject), nameof(OptimizeHook));

        public static bool PatchSuccess { get; private set; }

        public static int PatchFailures { get; private set; }

        static OptimizerInject()
        {
            // Initialize settings and statistics here so it happens on the main Unity thread
            _ = Optimizer.RemovedInstructions;
            Global.ExternInfo.Init();
            try { Early(); } catch (Exception x) { Debug.LogWarning("[Optimizer] programs may differ from compile to compile: " + x.Message); }
            AssemblyReloadEvents.beforeAssemblyReload += Optimizer.SaveStats;
            AssemblyReloadEvents.afterAssemblyReload += RunPostAssemblyBuildRefresh;
        }

        /// <summary>
        /// What UdonSharp needs from the first moment of a compile. Its own compile after a reload starts in the same event as RunPostAssemblyBuildRefresh, before it, and has read the source files by then:
        /// so these are in place before that event, under a name of their own that is never taken out.
        /// </summary>
        private static void Early()
        {
            var early = new Harmony(HARMONY_ID + ".Early");
            using (new UdonSharpUtils.UdonSharpAssemblyLoadStripScope())
            {
                early.Patch(AccessTools.Method(typeof(CompilationContext), nameof(CompilationContext.LoadSyntaxTreesAndCreateModules)), null, new HarmonyMethod(AccessTools.Method(typeof(OptimizerInject), nameof(SteadyFiles))));
                // An entry point must not depend on which program is written out first
                early.Patch(AccessTools.Method(typeof(BoundPropertyAccessExpression), nameof(BoundPropertyAccessExpression.BindPropertyAccess)), null, new HarmonyMethod(AccessTools.Method(typeof(OptimizerInject), nameof(MarkExports))));
            }
        }

        /* UdonSharp Hooks */
        private static void RunPostAssemblyBuildRefresh()
        {
            using (new UdonSharpUtils.UdonSharpAssemblyLoadStripScope())
            {
                Harmony.UnpatchAll(HARMONY_ID);
                PatchFailures = 0;

                // Inject Optimizer into UdonSharp
                MethodInfo target = AccessTools.Method(typeof(UdonSharpCompilerV1), "EmitAllPrograms");
                MethodInfo transpiler = AccessTools.Method(typeof(OptimizerInject), nameof(TranspilerEmit));
                Harmony.Patch(target, null, null, new HarmonyMethod(transpiler));

                // Add debug string to return address values for identification
                MethodInfo emitReturnAddr = AccessTools.Method(typeof(BoundUserMethodInvocationExpression), nameof(BoundUserMethodInvocationExpression.EmitValue));
                MethodInfo retAddrLabel = AccessTools.Method(typeof(OptimizerInject), nameof(ReturnValueTranspiler));
                Harmony.Patch(emitReturnAddr, null, null, new HarmonyMethod(retAddrLabel));

                // Add debug string to switch table values for identification
                MethodInfo emitJumpTable = AccessTools.Method(typeof(BoundSwitchStatement), "EmitJumpTableSwitchStatement");
                MethodInfo jumpTableLabel = AccessTools.Method(typeof(OptimizerInject), nameof(SwitchTableTranspiler));
                Harmony.Patch(emitJumpTable, null, null, new HarmonyMethod(jumpTableLabel));

                // Fix UdonSharp creating unnecessary additional variables for __this
                // Done in post instead for statistics
                /*
                MethodInfo udonThis = AccessTools.Method(typeof(ValueTable), nameof(ValueTable.GetUdonThisValue));
                MethodInfo udonThisFix = AccessTools.Method(typeof(OptimizerInject), nameof(UdonThisFix));
                harmony.Patch(udonThis, new HarmonyMethod(udonThisFix));
                //*/

                // Add hook to compiler to reset optimizer's global counters
                MethodInfo emitProgram = AccessTools.Method(typeof(UdonSharpCompilerV1), "EmitAllPrograms");
                MethodInfo optPre = AccessTools.Method(typeof(Optimizer), nameof(Optimizer.ResetGlobalCounters));
                MethodInfo optPost = AccessTools.Method(typeof(OptimizerInject), nameof(LogGlobalCounters));
                Harmony.Patch(emitProgram, new HarmonyMethod(optPre), new HarmonyMethod(optPost));

                // The same source has to give the same program each time
                Harmony.Patch(AccessTools.Method(typeof(EmitContext), nameof(EmitContext.Emit)), null, null, new HarmonyMethod(AccessTools.Method(typeof(OptimizerInject), nameof(SteadyTranspiler))));

                // For the build of a scene: which asset a program belongs to
                Harmony.Patch(AccessTools.Method(typeof(UdonSharpCompilerV1), "AssembleProgram"), null, new HarmonyMethod(AccessTools.Method(typeof(Global.SceneBuild), nameof(Global.SceneBuild.Assembled))));
            }
        }

        private static void OptimizeHook(EmitContext moduleEmitContext)
        {
            Optimizer.OptimizeProgram(moduleEmitContext);
        }

        private static void LogGlobalCounters()
        {
            int n = Optimizer.RemovedInstructions;
            if (!sorted && OptimizerSettings.Instance.EnableOptimizer && OptimizerSettings.Instance.GlobalSteady) Debug.Log("[Optimizer] this compile had read its files before the optimizer was ready: its programs are right, but not in the steady order"); sorted = false;
            // (longer is not slower: small methods and short loops are written out where they are used, so fewer steps run)
            Debug.Log($"[Optimizer] Programs are {System.Math.Abs(n)} instructions {(n >= 0 ? "shorter" : "longer (methods and loops written out in place, so that fewer run)")}, {Optimizer.RemovedVariables} variables fewer");
            Global.SceneBuild.CompileEnds(); Global.Compiled.End(Global.ProgramCache.Hits, Global.ProgramCache.Misses); Global.ProgramCache.End(); Global.SelfTest.End();
        }

        private static IEnumerable<CodeInstruction> TranspilerEmit(IEnumerable<CodeInstruction> instructions)
        {
            List<CodeInstruction> instrs = new List<CodeInstruction>(instructions);
            bool ldftn = false;
            foreach (CodeInstruction instr in instrs)
            {
                // Locate the internal lambda function
                if (instr.opcode == OpCodes.Ldftn)
                {
                    MethodInfo transpiler = AccessTools.Method(typeof(OptimizerInject), nameof(TranspilerDump));
                    Harmony.Patch((MethodBase)instr.operand, null, null, new HarmonyMethod(transpiler));
                    ldftn = true;
                }
            }
            if (!ldftn)
            {
                Debug.LogError("[Optimizer] Failed to locate internal parallel function");
            }
            return instrs;
        }

        private static IEnumerable<CodeInstruction> TranspilerDump(IEnumerable<CodeInstruction> instructions)
        {
            List<CodeInstruction> instrs = new List<CodeInstruction>(instructions);
            bool patched = false;
            bool already = false;
            bool foundEmitContext = false;
            int emitContextLocal = -1;
            for (int i = 0; i < instrs.Count; i++)
            {
                CodeInstruction instr = instrs[i];
                if (instr.opcode == OpCodes.Newobj && instr.ToString() == "newobj System.Void UdonSharp.Compiler.Emit.EmitContext::.ctor(UdonSharp.Compiler.Assembly.AssemblyModule module, Microsoft.CodeAnalysis.ITypeSymbol emitType)")
                {
                    CodeInstruction next = instrs[i + 1];
                    if (next.IsStloc())
                    {
                        foundEmitContext = true;
                        emitContextLocal = LocalIndex(next);
                    }
                    else
                    {
                        Debug.LogError("[Optimizer] Expected stloc after newobj EmitContext");
                    }
                }
                if (instr.opcode == OpCodes.Stfld && instr.operand.ToString() == "System.Collections.Generic.Dictionary`2[System.String,UdonSharp.Compiler.FieldDefinition] fieldDefinitions")
                {
                    if (foundEmitContext)
                    {
                        if (instrs[i + 1].opcode == OpCodes.Ldarg_0)
                        {
                            instrs.InsertRange(i + 1, new List<CodeInstruction>
                            {
                                new CodeInstruction(OpCodes.Ldloc, emitContextLocal),
                                new CodeInstruction(OpCodes.Call, optimizerInject)
                            });
                            patched = true;
                        }
                        else if (instrs[i + 1].opcode == OpCodes.Ldloc && instrs[i + 2].opcode == OpCodes.Call && (MethodInfo)instrs[i + 2].operand == optimizerInject)
                        {
                            already = true;
                        }
                    }
                    else
                    {
                        Debug.LogError("[Optimizer] Found injection point but missing EmitContext");
                    }
                    break;
                }
            }

            PatchSuccess = patched || already;
            if (patched)
            {
                Debug.Log("[Optimizer] Activated");
            }
            else if (!already)
            {
                Debug.LogError("[Optimizer] Failed to inject");
            }
            return instrs;
        }

        // "foreach (var methodSymbol in setToEmit)": the set was filled in the order in which the methods were first met while binding. What a symbol refers to is noted only on the thread that makes the symbol,
        // so that order is another one in each compile. The set stays the same, only its order is made one of its own.
        /// <summary>
        /// UdonSharp binds all scripts, then writes them out in many threads. A method of another behaviour is marked as an entry point when the call is bound, but the accessors of a property only when the
        /// access is written out (BoundPropertyAccessExpression.EmitValue): too late for a program that is already out. Public ones are entry points anyway; an internal one was there or not by chance.
        /// </summary>
        private static void MarkExports(SyntaxNode node, PropertySymbol propertySymbol, BoundExpression sourceExpression)
        {
            if (!OptimizerSettings.Instance.EnableOptimizer || !OptimizerSettings.Instance.FixLostExports || sourceExpression == null || sourceExpression.IsThis || propertySymbol == null) return;
            // read, written or both, as the syntax has it
            SyntaxNode at = node; while (at?.Parent is MemberAccessExpressionSyntax m && m.Name == at || at?.Parent is ParenthesizedExpressionSyntax) at = at.Parent;
            bool get = true, set = false;
            if (at?.Parent is AssignmentExpressionSyntax a && a.Left == at) { set = true; get = !a.IsKind(SyntaxKind.SimpleAssignmentExpression); }
            else if (at?.Parent is PostfixUnaryExpressionSyntax || at?.Parent is PrefixUnaryExpressionSyntax p && (p.IsKind(SyntaxKind.PreIncrementExpression) || p.IsKind(SyntaxKind.PreDecrementExpression))) set = true;
            if (get && propertySymbol.GetMethod is UdonSharpBehaviourMethodSymbol g) g.MarkNeedsReferenceExport();
            if (set && propertySymbol.SetMethod is UdonSharpBehaviourMethodSymbol s) s.MarkNeedsReferenceExport();
        }

        /// <summary>The source files are read by many threads into a bag. In its order the members of a partial class came out, the numbers in the names of parameters, and with them every program that calls it.</summary>
        private static bool sorted;
        private static void SteadyFiles(ModuleBinding[] __result)
        {
            sorted = true;
            if (__result != null && OptimizerSettings.Instance.EnableOptimizer && OptimizerSettings.Instance.GlobalSteady) System.Array.Sort(__result, (a, b) => string.CompareOrdinal(a.filePath, b.filePath));
        }

        private static IEnumerable<CodeInstruction> SteadyTranspiler(IEnumerable<CodeInstruction> instructions)
        {
            MethodInfo each = AccessTools.Method(typeof(HashSet<MethodSymbol>), nameof(HashSet<MethodSymbol>.GetEnumerator)); int found = 0;
            foreach (CodeInstruction i in instructions)
            {
                if ((i.opcode == OpCodes.Callvirt || i.opcode == OpCodes.Call) && i.operand is MethodInfo m && m == each) { i.opcode = OpCodes.Call; i.operand = AccessTools.Method(typeof(OptimizerInject), nameof(Steady)); found++; }
                yield return i;
            }
            // (not a patch failure: programs are right without it, only not the same each time)
            if (found != 1) Debug.LogWarning($"[Optimizer] UdonSharp's list of methods was not found ({found}): programs may differ from compile to compile, and are then optimized anew");
        }

        private static HashSet<MethodSymbol>.Enumerator Steady(HashSet<MethodSymbol> set)
        {
            if (set.Count < 2 || !OptimizerSettings.Instance.EnableOptimizer || !OptimizerSettings.Instance.GlobalSteady) return set.GetEnumerator();
            var order = new List<(string name, int was, MethodSymbol method)>(set.Count); foreach (MethodSymbol m in set) order.Add((m.RoslynSymbol?.ToDisplayString() ?? m.GetType().Name, order.Count, m));
            order.Sort((a, b) => { int c = string.CompareOrdinal(a.name, b.name); return c != 0 ? c : a.was.CompareTo(b.was); });
            var sorted = new HashSet<MethodSymbol>(); foreach (var o in order) sorted.Add(o.method); return sorted.GetEnumerator();
        }

        private static IEnumerable<CodeInstruction> ReturnValueTranspiler(IEnumerable<CodeInstruction> instrEnumerator)
        {
            List<CodeInstruction> instr = new List<CodeInstruction>(instrEnumerator);

            // Locate CreateGlobalInternalValue call
            bool patched = false;
            for (int i = 0; i < instr.Count; i++)
            {
                CodeInstruction inst = instr[i];

                if (inst.opcode == OpCodes.Ldloc_0 && i < instr.Count - 4)
                {
                    CodeInstruction inst2 = instr[i + 1];
                    CodeInstruction inst3 = instr[i + 2];
                    CodeInstruction inst4 = instr[i + 3];
                    CodeInstruction inst5 = instr[i + 4];
                    if ((inst2.opcode == OpCodes.Ldfld) &&
                        (inst3.opcode == OpCodes.Ldc_I4_S && (sbyte)inst3.operand == 14) &&
                        (inst4.opcode == OpCodes.Callvirt && (MethodInfo)inst4.operand == AccessTools.Method(typeof(AbstractPhaseContext), nameof(AbstractPhaseContext.GetTypeSymbol), new Type[] { typeof(SpecialType) })) &&
                        (inst5.opcode == OpCodes.Callvirt && (MethodInfo)inst5.operand == AccessTools.Method(typeof(EmitContext), nameof(EmitContext.CreateGlobalInternalValue))))
                    {
                        // Add get_TopTable()
                        instr.Insert(i, new CodeInstruction(OpCodes.Callvirt, AccessTools.Method(typeof(EmitContext), "get_TopTable")));

                        // Inject debug string for easy optimizer analysis
                        instr.InsertRange(instr.IndexOf(inst5), new List<CodeInstruction>
                        {
                            new CodeInstruction(OpCodes.Ldstr, "RetAddress"),
                            new CodeInstruction(OpCodes.Callvirt, AccessTools.Method(typeof(ValueTable), "CreateGlobalInternalValue")),
                        });
                        instr.Remove(inst5);

                        patched = true;
                        break;
                    }
                }
            }

            if (!patched)
            {
                Debug.LogWarning("[Optimizer] Failed to add debug string to return value");
                PatchFailures++;
                return instrEnumerator;
            }

            return instr;
        }

        private static IEnumerable<CodeInstruction> SwitchTableTranspiler(IEnumerable<CodeInstruction> instrEnumerator)
        {
            List<CodeInstruction> instr = new List<CodeInstruction>(instrEnumerator);

            // Locate CreateGlobalInternalValue call
            bool patched = false;
            for (int i = 0; i < instr.Count; i++)
            {
                CodeInstruction inst = instr[i];

                if (inst.opcode == OpCodes.Ldarg_1 && i < instr.Count - 5)
                {
                    CodeInstruction inst2 = instr[i + 1];
                    CodeInstruction inst3 = instr[i + 2];
                    CodeInstruction inst4 = instr[i + 3];
                    CodeInstruction inst5 = instr[i + 4];
                    CodeInstruction inst6 = instr[i + 5];
                    if ((inst2.opcode == OpCodes.Ldc_I4_S && (sbyte)inst2.operand == 14) &&
                        (inst3.opcode == OpCodes.Callvirt && ((MethodInfo)inst3.operand).Name == nameof(AbstractPhaseContext.GetTypeSymbol)) &&
                        (inst4.opcode == OpCodes.Ldarg_1) &&
                        (inst5.opcode == OpCodes.Callvirt && (MethodInfo)inst5.operand == AccessTools.Method(typeof(TypeSymbol), nameof(TypeSymbol.MakeArrayType), new Type[] { typeof(AbstractPhaseContext) })) &&
                        (inst6.opcode == OpCodes.Callvirt && (MethodInfo)inst6.operand == AccessTools.Method(typeof(EmitContext), nameof(EmitContext.CreateGlobalInternalValue))))
                    {
                        // Add get_TopTable()
                        instr.Insert(i, new CodeInstruction(OpCodes.Callvirt, AccessTools.Method(typeof(EmitContext), "get_TopTable")));

                        // Inject debug string for easy optimizer analysis
                        instr.InsertRange(instr.IndexOf(inst6), new List<CodeInstruction>
                        {
                            new CodeInstruction(OpCodes.Ldstr, "SwitchTable"),
                            new CodeInstruction(OpCodes.Callvirt, AccessTools.Method(typeof(ValueTable), "CreateGlobalInternalValue")),
                        });
                        instr.Remove(inst6);

                        patched = true;
                        break;
                    }
                }
            }

            if (!patched)
            {
                PatchFailures++;
                Debug.LogWarning("[Optimizer] Failed to add debug string to switch jump table");
                return instrEnumerator;
            }

            return instr;
        }

        /*
        private static bool UdonThisFix(ref ValueTable __instance, ref Value __result, ref TypeSymbol type)
        {
            Type systemType = type.UdonType.SystemType;
            foreach (Value globalValue in __instance.GlobalTable.Values)
            {
                if ((globalValue.Flags & Value.ValueFlags.UdonThis) != 0 && globalValue.UdonType.SystemType == systemType)
                {
                    __result = globalValue;
                    if (globalValue.UdonType != type)
                    {
                        Interlocked.Increment(ref Optimizer.removedThisTotal);
                    }
                    return false;
                }
            }
            return true;
        }
        //*/

        private static int LocalIndex(CodeInstruction code)
        {
            if (code.opcode == OpCodes.Ldloc_0 || code.opcode == OpCodes.Stloc_0) return 0;
            else if (code.opcode == OpCodes.Ldloc_1 || code.opcode == OpCodes.Stloc_1) return 1;
            else if (code.opcode == OpCodes.Ldloc_2 || code.opcode == OpCodes.Stloc_2) return 2;
            else if (code.opcode == OpCodes.Ldloc_3 || code.opcode == OpCodes.Stloc_3) return 3;
            else if (code.opcode == OpCodes.Ldloc_S || code.opcode == OpCodes.Ldloc) return Convert.ToInt32(code.operand);
            else if (code.opcode == OpCodes.Stloc_S || code.opcode == OpCodes.Stloc) return Convert.ToInt32(code.operand);
            else if (code.opcode == OpCodes.Ldloca_S || code.opcode == OpCodes.Ldloca) return Convert.ToInt32(code.operand);
            else throw new ArgumentException("Instruction is not a load or store", nameof(code));
        }
    }
}