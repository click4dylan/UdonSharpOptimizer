/*
 * Unofficial UdonSharp Optimizer
 * Written by BlueAmulet
 */

using System;
using System.IO;
using System.Threading;
using UdonSharp.Compiler.Assembly;
using UdonSharp.Compiler.Assembly.Instructions;
using UdonSharp.Compiler.Emit;
using UdonSharpOptimizer.Optimizations;
using UdonSharpOptimizer.Passes;
using UnityEngine;

namespace UdonSharpOptimizer
{
    // Handles running all optimization passes
    internal static class Optimizer
    {
        public static readonly string Version = "1.2.0, whole-program 2";

        private static readonly OptimizerSettings Settings = OptimizerSettings.Instance;

        // Keys for persisting statistics
        private static readonly string InstructionsStatsKey = OptimizerStats.KeyFor("Instructions");
        private static readonly string VariablesStatsKey = OptimizerStats.KeyFor("Variables");
        private static readonly string ThisTotalStatsKey = OptimizerStats.KeyFor("ThisTotal");

        // Various statistics
        private static int RemovedInstructionsCounter = OptimizerStats.Load(InstructionsStatsKey);
        private static int RemovedVariablesCounter = OptimizerStats.Load(VariablesStatsKey);
        private static int RemovedThisTotalCounter = OptimizerStats.Load(ThisTotalStatsKey);

        // For Settings panel
        public static int RemovedInstructions => RemovedInstructionsCounter;
        public static int RemovedVariables => RemovedVariablesCounter;
        public static int RemovedThisTotal => RemovedThisTotalCounter;

        // Optimizations
        private static readonly IInstructionPass[] Optimizations = {
            new OPTCopyLoad(),
            new OPTCopyTest(),
            new OPTStoreCopy(),
            new OPTDoubleCopy(),
            new OPTUnreadCopy(),
            new OPTDirectJump(),
            new OPTTailCall(),
        };

        private static readonly IOptimizerPass[] Passes = {
            new InitializeContextPass(),
            new PeepholeOptimizationPass(Optimizations),
            new VariableReductionPass(),
            new FinalizePass(),
        };

        // Required to remove beforefieldinit flag and force consistent static initialization
        static Optimizer()
        {
        }

        internal static void ResetGlobalCounters()
        {
            Global.ProgramCache.Begin(Settings);
            Global.SceneBuild.CompileStarts();
            Global.Compiled.Begin();
            RemovedInstructionsCounter = 0;
            RemovedVariablesCounter = 0;
            RemovedThisTotalCounter = 0;
            foreach (IInstructionPass optimization in Optimizations)
            {
                optimization.ResetStats();
            }
        }

        internal static void AddGlobalCounters(OptimizerContext context)
        {
            Interlocked.Add(ref RemovedInstructionsCounter, context.RemovedInstrs);
            Interlocked.Add(ref RemovedVariablesCounter, context.RemovedValues);
            Interlocked.Add(ref RemovedThisTotalCounter, context.RemovedThis);
        }

        internal static void SaveStats()
        {
            OptimizerStats.Save(InstructionsStatsKey, RemovedInstructionsCounter);
            OptimizerStats.Save(VariablesStatsKey, RemovedVariablesCounter);
            OptimizerStats.Save(ThisTotalStatsKey, RemovedThisTotalCounter);
            foreach (IInstructionPass optimization in Optimizations)
            {
                optimization.SaveStats();
            }
        }

        internal static void OnGUI()
        {
            foreach (IInstructionPass optimization in Optimizations)
            {
                optimization.OnGUI();
            }
        }

        internal static void OptimizeProgram(EmitContext moduleEmitContext)
        {
            if (!Settings.EnableOptimizer)
            {
                return;
            }

            int before = Global.Compiled.Size(moduleEmitContext);
            if (Settings.Excludes(moduleEmitContext.EmitType?.ToString()))
            {
                Global.Compiled.Add(moduleEmitContext, before, "It is on the list of excluded programs in the settings.", null);
                return;
            }

            // Without the labels on return addresses and switch tables they would keep their old values, and programs would jump astray
            if (OptimizerInject.PatchFailures > 0)
            {
                return;
            }

            OptimizerContext context = new OptimizerContext(moduleEmitContext);
            context.RememberTables();
            Global.Original original = null;
            string refused = null;
            try
            {
                if (Settings.GlobalOptimizer && Settings.EnableOptimizer)
                {
                    if (Global.SceneBuild.Keeping) original = new Global.Original(context);
                    var whole = new OptimizerContext(moduleEmitContext);
                    whole.RememberTables();
                    Passes[0].Execute(whole);
                    if (Whole(whole, Settings, null)) { if (original != null) Global.SceneBuild.Keep(original, whole.Notes, null); Global.Compiled.Add(moduleEmitContext, before, null, whole.Notes); return; }
                    refused = whole.Refused;
                }
                foreach (IOptimizerPass pass in Passes)
                {
                    pass.Execute(context);
                }
                if (original != null) Global.SceneBuild.Keep(original, context.Notes, refused);
                Global.Compiled.Add(moduleEmitContext, before, refused ?? "The whole-program optimizer is switched off in the settings.", null);
            }
            catch (Exception ex)
            {
                // the program stays as UdonSharp made it
                context.RestoreTables();
                Global.Compiled.Add(moduleEmitContext, before, "The optimizer failed on it (" + ex.Message + "), so it stays as UdonSharp made it.", null);
                Debug.LogWarning($"[Optimizer] {moduleEmitContext.EmitType} left as it is: {(ex is OptimizerAbortException ? ex.Message : ex.ToString())}");
            }
        }

        /// <summary>The whole-program optimizer, or its kept result. The context has been initialized. False: the module is as it was.</summary>
        internal static bool Whole(OptimizerContext whole, OptimizerSettings set, Global.Facts facts)
        {
            Global.ProgramCache.Entry entry = Global.ProgramCache.On ? Global.ProgramCache.Entry.Of(whole, set, facts) : null;
            Global.Original before = null;
            if (Global.SelfTest.On && entry != null) { Global.SelfTest.Keys(whole, set, facts); before = new Global.Original(whole); }
            byte[] kept = entry != null && (facts != null || Global.ProgramCache.SameEntries(entry, whole)) ? Global.ProgramCache.Find(entry) : null;
            if (kept != null && !set.GlobalCacheCheck && entry.Restore(kept)) { AddGlobalCounters(whole); return true; }
            if (!Global.GlobalPass.Execute(whole, set, facts)) return false;
            if (entry == null) return true;
            byte[] made = entry.Record();
            if (before != null) Global.SelfTest.Round(before, whole, entry, made);
            if (kept == null) Global.ProgramCache.Keep(entry, made);
            else if (!Global.ProgramCache.Same(kept, made))
            {
                Debug.LogError($"[Optimizer] {entry.Name}: the kept program is not what the optimizer makes. The new one is used; please report this and set Global Cache off");
                Global.ProgramCache.Keep(entry, made);
            }
            return true;
        }

        // Utility methods
        internal static bool IsExternWrite(AssemblyInstruction instr)
        {
            if (instr is ExternInstruction extInst)
            {
                return !extInst.Extern.ExternSignature.EndsWith("__SystemVoid", StringComparison.Ordinal);
            }
            return instr is ExternGetInstruction;
        }

        internal static bool IsPrivate(Value value)
        {
            return value.IsInternal || value.IsLocal;
        }
    }
}