using System;
using System.Collections.Generic;
using HarmonyLib;
using UdonSharp.Compiler;
using UdonSharp.Compiler.Assembly;
using UdonSharp.Compiler.Assembly.Instructions;
using UdonSharp.Compiler.Emit;
using UnityEngine;

namespace UdonSharpOptimizer.Global
{
    /// <summary>With UDON_OPT_PROFILE=1: where the optimizer's own time goes, summed over all threads, and the programs that take longest.</summary>
    internal static class Clock
    {
        internal static readonly bool On = Environment.GetEnvironmentVariable("UDON_OPT_PROFILE") == "1"; private static readonly System.Collections.Concurrent.ConcurrentDictionary<string, long> Sum = new System.Collections.Concurrent.ConcurrentDictionary<string, long>();
        internal static long Now => On ? System.Diagnostics.Stopwatch.GetTimestamp() : 0;
        internal static void Add(string what, ref long since) { if (!On) return; long now = System.Diagnostics.Stopwatch.GetTimestamp(), d = now - since; Sum.AddOrUpdate(what, d, (k, v) => v + d); since = now; }
        internal static void End()
        {
            if (!On) return; var l = new List<KeyValuePair<string, long>>(Sum); Sum.Clear(); l.Sort((a, b) => b.Value.CompareTo(a.Value)); var o = new System.Text.StringBuilder("[Clock]"); int programs = 0;
            foreach (var kv in l) { if (kv.Key.StartsWith("program ", StringComparison.Ordinal) && ++programs > 12) continue; o.Append("\n[Clock] " + kv.Key + " " + (kv.Value / (double)System.Diagnostics.Stopwatch.Frequency).ToString("F2") + " s"); } Debug.Log(o.ToString());
        }
    }

    /// <summary>
    /// With UDON_OPT_SELFTEST=1 only: changes each kind of thing that a program is made of, one at a time, and asks whether the key of the cache changes with it; and puts a kept program back and records it again.
    /// A key that stays the same after a change would mean that an old program could be taken for a new one.
    /// </summary>
    internal static class SelfTest
    {
        internal static readonly bool On = Environment.GetEnvironmentVariable("UDON_OPT_SELFTEST") == "1";
        internal static int Checks, Bad;
        private static readonly AccessTools.FieldRef<object, List<AssemblyInstruction>> Instructions = AccessTools.FieldRefAccess<List<AssemblyInstruction>>(typeof(AssemblyModule), "_instructions");
        private static readonly AccessTools.FieldRef<object, List<MethodDebugInfo>> DebugInfos = AccessTools.FieldRefAccess<List<MethodDebugInfo>>(typeof(AssemblyDebugInfo), "_methodDebugInfos");
        private static readonly System.Reflection.MethodInfo SetFlags = AccessTools.PropertySetter(typeof(Value), "Flags");

        /// <summary>The module is as UdonSharp made it, and is so again afterwards.</summary>
        internal static void Keys(OptimizerContext c, OptimizerSettings set, Facts facts)
        {
            var first = ProgramCache.Entry.Of(c, set, facts); if (first == null) return; string key = first.Key; var q = new System.Random(key.GetHashCode()); int unfit = ProgramCache.Unfit;
            void Same(string what) { System.Threading.Interlocked.Increment(ref Checks); if (ProgramCache.Entry.Of(c, set, facts)?.Key != key) Fault("the key changes by itself after " + what); }
            void Changed(string what) { System.Threading.Interlocked.Increment(ref Checks); if (ProgramCache.Entry.Of(c, set, facts)?.Key == key) Fault("the key does not see " + what); }
            void Fault(string s) { System.Threading.Interlocked.Increment(ref Bad); Debug.LogError("[SelfTest] " + c.ModuleEmitContext.EmitType + ": " + s); }
            Same("nothing");
            var tables = new List<ValueTable>(UdonSharpOptimizer.Passes.VariableReductionPass.GatherTables(c)); var all = new List<Value>(); foreach (ValueTable t in tables) all.AddRange(t.Values);

            // constants and first values
            var seen = new HashSet<string>();
            foreach (Value v in all)
            {
                object was = v.DefaultValue; object now = Other(was); if (now == null || !seen.Add(was.GetType().Name + v.Flags)) continue; v.DefaultValue = now; Changed("another " + was.GetType().Name + " in " + v.UniqueID); v.DefaultValue = was;
            }
            for (int k = 0; k < 3; k++) { Value v = all[q.Next(all.Count)]; Value.ValueFlags f = v.Flags; SetFlags.Invoke(v, new object[] { f ^ Value.ValueFlags.UsedRecursively }); Changed("other flags of " + v.UniqueID); SetFlags.Invoke(v, new object[] { f }); }
            foreach (ValueTable t in tables) if (t.Values.Count > 1) { Value v = t.Values[0]; t.Values.RemoveAt(0); Changed("a variable less"); t.Values.Add(v); Changed("another order of variables"); t.Values.RemoveAt(t.Values.Count - 1); t.Values.Insert(0, v); break; }

            // code
            var done = new HashSet<string>();
            for (int i = 0; i < c.Instrs.Count; i++)
            {
                AssemblyInstruction ins = c.Instrs[i]; if (!done.Add(ins.GetType().Name)) continue; AssemblyInstruction other = null; Value any = all[q.Next(all.Count)];
                switch (ins)
                {
                    case PushInstruction p: other = new PushInstruction(p.PushValue == any ? all[(all.IndexOf(any) + 1) % all.Count] : any); break;
                    case CopyInstruction p: other = new CopyInstruction(p.TargetValue, p.SourceValue); break;
                    case JumpInstruction p: other = new JumpInstruction(new JumpLabel { Address = p.JumpTarget.Address + 8 }); break;
                    case JumpIfFalseInstruction p: other = new JumpIfFalseInstruction(new JumpLabel { Address = p.JumpTarget.Address + 8 }, p.ConditionValue); break;
                    case ExternInstruction p: other = new ExternInstruction(new Sig { ExternSignature = p.Extern.ExternSignature + "x" }); break;
                    case Comment p: other = new Comment(p.Comment + "x"); break;
                    case RetInstruction p: other = new RetInstruction(p.RetValRef == any ? null : any); break;
                    case NopInstruction _: other = new Comment("x"); break;
                }
                if (other == null) continue; other.InstructionAddress = ins.InstructionAddress; c.Instrs[i] = other; Changed("another " + ins.GetType().Name); c.Instrs[i] = ins;
            }
            if (c.Instrs.Count > 0) { AssemblyInstruction last = c.Instrs[c.Instrs.Count - 1]; c.Instrs.RemoveAt(c.Instrs.Count - 1); Changed("an instruction less"); c.Instrs.Add(last); }

            // lines, settings, facts
            List<MethodDebugInfo> d = DebugInfos(c.ModuleEmitContext.DebugInfo); if (d != null && d.Count > 0) { string n = d[0].methodName; d[0].methodName += "x"; Changed("another name of a method"); d[0].methodName = n; foreach (MethodDebugInfo m in d) if (m.debugMarkers != null && m.debugMarkers.Count > 0) { MethodDebugMarker k = m.debugMarkers[0], w = k; w.startLine++; m.debugMarkers[0] = w; Changed("another source line"); m.debugMarkers[0] = k; break; } }
            foreach (System.Reflection.FieldInfo f in typeof(OptimizerSettings).GetFields(System.Reflection.BindingFlags.Public | System.Reflection.BindingFlags.Instance))
            {
                if (!f.Name.StartsWith("Global", StringComparison.Ordinal) || f.Name.StartsWith("GlobalCache", StringComparison.Ordinal)) continue; OptimizerSettings copy = Copy(set); f.SetValue(copy, f.FieldType == typeof(bool) ? (object)!(bool)f.GetValue(set) : (int)f.GetValue(set) + 1);
                System.Threading.Interlocked.Increment(ref Checks); if (ProgramCache.Entry.Of(c, copy, facts)?.Key == key) Fault("the key does not see the setting " + f.Name);
            }
            var some = new Facts(); some.Lengths["x"] = 3; System.Threading.Interlocked.Increment(ref Checks); string with = ProgramCache.Entry.Of(c, set, some)?.Key; if (with == key) Fault("the key does not see the scene"); some.Lengths["x"] = 4; if (ProgramCache.Entry.Of(c, set, some)?.Key == with) Fault("the key does not see another length in the scene");
            Same("all changes taken back");
        }

        private sealed class Sig : UdonSharp.Compiler.Symbols.IExternSymbol { public string ExternSignature { get; set; } }
        // (ScriptableObjects are made on the main thread only)
        private static readonly System.Reflection.MethodInfo Clone = typeof(object).GetMethod("MemberwiseClone", System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic);
        private static OptimizerSettings Copy(OptimizerSettings s) => (OptimizerSettings)Clone.Invoke(s, null);

        private static object Other(object v)
        {
            switch (v)
            {
                case bool x: return !x; case int x: return x ^ 1; case uint x: return x ^ 1; case long x: return x ^ 1; case float x: return x == 0f ? (BitConverter.ToInt32(BitConverter.GetBytes(x), 0) == 0 ? -0f : 0f) : -x; case double x: return x == 0.0 ? 1e-300 : -x; case string x: return x + " "; case char x: return (char)(x ^ 1);
                case Matrix4x4 x: x.m13 += 1f; return x; case Ray x: return new Ray(x.origin + Vector3.up, x.direction); case decimal x: return x + 1m; case Quaternion x: x.w += 1f; return x; case Color x: x.a += 1f; return x; case Vector2 x: x.y += 1f; return x; case long[] x: { if (x.Length == 0) return new long[1]; var y = (long[])x.Clone(); y[0] ^= 1; return y; }
                case Vector3 x: return new Vector3(x.x, x.y, x.z == 0f ? -0f : -x.z).z.Equals(x.z) ? new Vector3(x.x + 1f, x.y, x.z) : new Vector3(x.x, x.y, -x.z); case uint[] x: { if (x.Length == 0) return new uint[1]; var y = (uint[])x.Clone(); y[y.Length - 1] ^= 8; return y; }
                default: return null;
            }
        }

        /// <summary>The optimized program is in the module: put the kept form of it into the untouched module and compare what comes out.</summary>
        internal static void Round(Original was, OptimizerContext c, ProgramCache.Entry entry, byte[] made)
        {
            if (made == null) return; System.Threading.Interlocked.Increment(ref Checks); string text = was.Emit.Module.BuildUasmStr(); uint heap = was.Emit.Module.GetHeapSize(); var defaults = new Dictionary<string, string>(); foreach (Value v in was.Emit.Module.RootTable.GetAllUniqueChildValues()) defaults[v.UniqueID] = Say(v.DefaultValue);
            was.PutBack(); if (!entry.Restore(made)) { System.Threading.Interlocked.Increment(ref Bad); Debug.LogError("[SelfTest] " + entry.Name + ": a kept program cannot be put back"); return; }
            string bad = was.Emit.Module.BuildUasmStr() != text ? "the code" : was.Emit.Module.GetHeapSize() != heap ? "the heap" : !ProgramCache.Same(entry.Record(), made) ? "its record" : null; foreach (Value v in was.Emit.Module.RootTable.GetAllUniqueChildValues()) if (!defaults.TryGetValue(v.UniqueID, out string d) || d != Say(v.DefaultValue)) bad = bad ?? "the value of " + v.UniqueID;
            // cut and damaged files
            var q = new System.Random(made.Length); for (int k = 0; k < 4 && bad == null; k++) { byte[] cut = new byte[q.Next(made.Length)]; Array.Copy(made, cut, cut.Length); was.PutBack(); if (entry.Restore(cut)) bad = "that a cut one is taken"; was.PutBack(); entry.Restore(made); if (was.Emit.Module.BuildUasmStr() != text) bad = bad ?? "the code after a cut one was refused"; }
            if (bad != null) { System.Threading.Interlocked.Increment(ref Bad); Debug.LogError("[SelfTest] " + entry.Name + ": a kept program differs from the one it was made of: " + bad); }
        }
        private static string Say(object v) => v == null ? "null" : v is Array a ? v.GetType().Name + a.Length + string.Join(",", (IEnumerable<object>)System.Linq.Enumerable.Cast<object>(a)) : Facts.Plain(v) ? Facts.Show(v) : v.ToString();
        internal static void End() { Clock.End(); if (On) Debug.Log("[SelfTest] cache: " + Checks + " checks, " + Bad + " bad"); Checks = Bad = 0; }
    }
}
