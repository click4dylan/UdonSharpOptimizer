using HarmonyLib;
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Threading.Tasks;
using Microsoft.CodeAnalysis;
using UdonSharp;
using UdonSharp.Compiler;
using UdonSharp.Compiler.Assembly;
using UdonSharp.Compiler.Assembly.Instructions;
using UdonSharp.Compiler.Emit;
using UdonSharp.Compiler.Symbols;
using UdonSharp.Compiler.Udon;
using UnityEditor;
using UnityEditor.Build;
using UnityEditor.Build.Reporting;
using UnityEngine;
using UnityEngine.SceneManagement;
using VRC.SDKBase.Editor.BuildPipeline;
using VRC.Udon;
using VRC.Udon.Common.Interfaces;
using VRC.Udon.ProgramSources;

namespace UdonSharpOptimizer.Global
{
    /// <summary>A program as UdonSharp made it, before any pass: everything that the passes change, so that it can be put back and worked on again with the scene's values.</summary>
    internal sealed class Original
    {
        private static readonly AccessTools.FieldRef<object, List<AssemblyInstruction>> Instructions = AccessTools.FieldRefAccess<List<AssemblyInstruction>>(typeof(AssemblyModule), "_instructions");
        private static readonly AccessTools.FieldRef<object, List<MethodDebugInfo>> DebugInfos = AccessTools.FieldRefAccess<List<MethodDebugInfo>>(typeof(AssemblyDebugInfo), "_methodDebugInfos");
        public readonly EmitContext Emit; public readonly List<AssemblyInstruction> Code; public readonly List<MethodDebugInfo> Lines;
        private readonly uint[] addresses; private readonly List<(ValueTable t, List<Value> v)> tables = new List<(ValueTable, List<Value>)>(); private readonly List<(Value v, object d)> defaults = new List<(Value, object)>();

        public Original(OptimizerContext context)
        {
            Emit = context.ModuleEmitContext; Code = new List<AssemblyInstruction>(Instructions(context.AssemblyModule)); addresses = Code.ConvertAll(i => i.InstructionAddress).ToArray();
            foreach (ValueTable t in UdonSharpOptimizer.Passes.VariableReductionPass.GatherTables(context)) { tables.Add((t, new List<Value>(t.Values))); foreach (Value v in t.Values) if (v.Flags == Value.ValueFlags.InternalGlobal) defaults.Add((v, v.DefaultValue is uint[] a ? a.Clone() : v.DefaultValue)); }
            List<MethodDebugInfo> d = DebugInfos(Emit.DebugInfo); Lines = d == null ? null : new List<MethodDebugInfo>(d);
        }

        public void PutBack()
        {
            Instructions(Emit.Module) = new List<AssemblyInstruction>(Code); for (int i = 0; i < Code.Count; i++) Code[i].InstructionAddress = addresses[i];
            foreach (var t in tables) { t.t.Values.Clear(); t.t.Values.AddRange(t.v); } foreach (var d in defaults) d.v.DefaultValue = d.d;
            List<MethodDebugInfo> now = DebugInfos(Emit.DebugInfo); if (now != null && Lines != null) { now.Clear(); now.AddRange(Lines); }
        }

        /// <summary>The source of an address: file, line (from 1) and method.</summary>
        public (string file, int line, string method) At(uint address)
        {
            if (Lines != null) foreach (MethodDebugInfo m in Lines)
            {
                if (address < m.methodStartAddress || address >= m.methodEndAddress) continue; int line = 0;
                if (m.debugMarkers != null) foreach (MethodDebugMarker k in m.debugMarkers) { if (k.startInstruction > (int)address) break; line = k.startLine + 1; }
                return (m.containingFilePath ?? "", line, m.methodName ?? "");
            }
            return ("", 0, "");
        }
        public string Spot(uint address) { var a = At(address); return a.line == 0 ? a.method : a.file.Substring(a.file.LastIndexOfAny(new[] { '/', '\\' }) + 1) + ":" + a.line; }
    }

    /// <summary>
    /// Before an upload: the programs are optimized once more with what is certain in the scene that is built. The results are assets in memory that only the copy of the scene in the build refers to; the scene on disk
    /// and the project's own programs stay as they are. Whatever is not understood keeps its ordinary program.
    /// </summary>
    internal static class SceneBuild
    {
        internal sealed class Made { public Original Original; public UdonSharpProgramAsset Asset; public string Name; public List<Note> Notes = new List<Note>(), SceneNotes; public List<AssemblyInstruction> Ordinary, Scene; public List<MethodDebugInfo> OrdinaryLines, SceneLines; public Facts Facts; public string Not; }

        internal static bool Keeping; private static readonly Dictionary<EmitContext, Made> Kept = new Dictionary<EmitContext, Made>();
        private static readonly FieldInfo Serialized = AccessTools.Field(typeof(UdonBehaviour), "serializedProgramAsset");
        private static readonly AccessTools.FieldRef<object, List<AssemblyInstruction>> Instructions = AccessTools.FieldRefAccess<List<AssemblyInstruction>>(typeof(AssemblyModule), "_instructions");
        private static readonly AccessTools.FieldRef<object, List<MethodDebugInfo>> DebugInfos = AccessTools.FieldRefAccess<List<MethodDebugInfo>>(typeof(AssemblyDebugInfo), "_methodDebugInfos");

        private class Before : IVRCSDKBuildRequestedCallback
        {
            public int callbackOrder => 99; // UdonSharp compiles for the upload at 100
            public bool OnBuildRequested(VRCSDKRequestedBuildType type) { if (type == VRCSDKRequestedBuildType.Scene) Begin(); return true; }
        }
        private class Process : IProcessSceneWithReport
        {
            // after everything that changes the scene (UdonSharp copies its fields at 1), before the SDK signs the programs (2147475455)
            public int callbackOrder => 2147470000;
            public void OnProcessScene(Scene scene, BuildReport report) { if (Application.isPlaying || EditorApplication.isPlayingOrWillChangePlaymode || !BuildPipeline.isBuildingPlayer) return; Run(scene); }
        }

        private const double MaxSeconds = 300; // an upload never waits longer for this: the programs that are left stay ordinary
        private static int builds;
        internal static void Begin() { builds++; Forget(); OptimizerSettings s = OptimizerSettings.Instance; Keeping = s.EnableOptimizer && s.GlobalOptimizer && (s.SceneOptimizer || s.WriteReport); }
        /// <summary>Programs are kept from the compile for the upload only. After any other one they are not those in the project any more.</summary>
        internal static void CompileStarts() { lock (Kept) Kept.Clear(); }
        internal static void CompileEnds() { Keeping = false; }
        internal static void Forget() { Keeping = false; lock (Kept) Kept.Clear(); }

        /// <summary>From the optimizer, on many threads: the program before and after its ordinary passes.</summary>
        internal static void Keep(Original original, List<Note> notes, bool taken)
        {
            var m = new Made { Original = original, Name = original.Emit.EmitType.ToString(), Notes = notes, Not = taken ? null : "the ordinary optimizer does not understand it" };
            m.Ordinary = Instructions(original.Emit.Module); List<MethodDebugInfo> d = DebugInfos(original.Emit.DebugInfo); m.OrdinaryLines = d == null ? null : new List<MethodDebugInfo>(d); lock (Kept) Kept[original.Emit] = m;
        }
        /// <summary>After UdonSharp has put a program together (patched in): which asset it belongs to.</summary>
        internal static void Assembled((INamedTypeSymbol, ModuleBinding) binding, EmitContext moduleEmitContext) { if (Keeping) lock (Kept) if (Kept.TryGetValue(moduleEmitContext, out Made m)) m.Asset = binding.Item2.programAsset; }

        internal static void Run(Scene scene, bool forget = true)
        {
            List<Made> all; lock (Kept) all = Kept.Values.Where(m => m.Asset != null).OrderBy(m => m.Name, StringComparer.Ordinal).ToList(); OptimizerSettings set = OptimizerSettings.Instance;
            if (all.Count == 0) { if (set.SceneOptimizer) Debug.Log("[Optimizer] this scene is built with the ordinary programs: UdonSharp did not compile for this build"); return; }
            var clock = System.Diagnostics.Stopwatch.StartNew(); SceneFacts facts = null; int swapped = 0; string failed = null;
            try { if (set.SceneOptimizer) facts = Work(scene, all, set, out swapped); }
            catch (Exception x) { failed = x.Message; Debug.LogWarning("[Optimizer] the scene is built with the ordinary programs: " + x); }
            try { if (set.WriteReport) Report.Write(all, facts, swapped, failed, clock.Elapsed.TotalSeconds, set); } catch (Exception x) { Debug.LogWarning("[Optimizer] no report: " + x.Message); }
            // UdonSharp still holds the line numbers of the ordinary programs, for its messages
            foreach (Made m in all) { List<MethodDebugInfo> d = DebugInfos(m.Original.Emit.DebugInfo); if (d != null && m.OrdinaryLines != null) { d.Clear(); d.AddRange(m.OrdinaryLines); } }
            // Unity may go through the scene more than once in a build
            if (forget) { int now = builds; EditorApplication.delayCall += () => { if (now == builds) Forget(); }; } else foreach (Made m in all) { m.Scene = null; m.SceneNotes = null; m.Facts = null; }
        }

        /// <summary>The start values of a behaviour, as UdonBehaviour.LoadProgram puts them on the heap.</summary>
        private static Func<string, object> Values(UdonBehaviour u, IUdonProgram program)
        {
            var given = new Dictionary<string, object>(StringComparer.Ordinal); foreach (string s in u.publicVariables.VariableSymbols) if (u.publicVariables.TryGetVariableType(s, out _)) { u.publicVariables.TryGetVariableValue(s, out object v); given[s] = v; }
            return n => given.TryGetValue(n, out object v) ? v : program.SymbolTable.TryGetAddressFromSymbol(n, out uint a) ? program.Heap.GetHeapVariable(a) : null;
        }

        private static SceneFacts Work(Scene scene, List<Made> all, OptimizerSettings set, out int swapped)
        {
            swapped = 0; var whole = System.Diagnostics.Stopwatch.StartNew(); var times = new List<string>(); double last = 0; void Time(string what) { double t = whole.Elapsed.TotalSeconds; times.Add(what + " " + (t - last).ToString("F1")); last = t; }
            GameObject[] roots = scene.GetRootGameObjects(); var here = new HashSet<UdonBehaviour>(); foreach (GameObject g in roots) here.UnionWith(g.GetComponentsInChildren<UdonBehaviour>(true));
            var everywhere = new HashSet<UdonBehaviour>(here); foreach (UnityEngine.Object o in EditorUtility.CollectDependencies(roots)) { if (o is UdonBehaviour u) everywhere.Add(u); else if (o is GameObject g) everywhere.UnionWith(g.transform.root.GetComponentsInChildren<UdonBehaviour>(true)); }
            var byAsset = new Dictionary<AbstractSerializedUdonProgramAsset, Made>(); foreach (Made m in all) { AbstractSerializedUdonProgramAsset a = m.Asset.SerializedProgramAsset; if (a != null) byAsset[a] = m; }

            string open = null; var programs = new Dictionary<Made, (SceneFacts.Member member, IUdonProgram program)>();
            foreach (UdonBehaviour u in everywhere)
            {
                var a = (AbstractSerializedUdonProgramAsset)Serialized.GetValue(u); if (a == null && u.programSource != null) a = u.programSource.SerializedProgramAsset; if (a == null) continue;
                if (!byAsset.TryGetValue(a, out Made m)) { if (!set.KeepsToItself(u.transform)) open = open ?? Foreign(a, u.name); continue; }
                if (!programs.TryGetValue(m, out var e))
                {
                    IUdonProgram p = a.RetrieveProgram(); if (p == null) throw new Exception("the program of " + m.Name + " cannot be read"); e = (new SceneFacts.Member { Name = m.Name, At = m.Original.Spot }, p); programs[m] = e;
                    foreach (IUdonSyncMetadata s in p.SyncMetadataTable.GetAllSyncMetadata()) e.member.Synced.Add(s.Name);
                    var net = a.GetNetworkCallingMetadata(); if (net != null) foreach (var c in net) if (c?.Parameters != null) foreach (var q in c.Parameters) e.member.FromNet.Add(q.Name);
                }
                e.member.Behaviours.Add(Values(u, e.program));
            }
            Time("scene read"); Made[] used = programs.Keys.OrderBy(m => m.Name, StringComparer.Ordinal).ToArray();
            string unread = null; Parallel.ForEach(used, m => { m.Original.PutBack(); try { programs[m].member.Code = Program.Build(Context(m)); } catch (Exception x) { unread = m.Name + " cannot be read: " + x.Message; } });
            Time("programs read"); var facts = new SceneFacts(used.Select(m => programs[m].member).ToList(), open ?? unread); foreach (Made m in used) m.Facts = facts.Of(programs[m].member);

            Time("fields followed"); var results = new Dictionary<Made, IUdonProgram>(); var clock = System.Diagnostics.Stopwatch.StartNew();
            ProgramCache.Begin(set);
            Parallel.ForEach(used.Where(m => m.Facts.Count > 0 && m.Not == null && !set.Excludes(m.Name)), m => { if (clock.Elapsed.TotalSeconds > MaxSeconds) { m.Not = "there was no time left for it"; return; } try { IUdonProgram p = Make(m, programs[m].program, set); lock (results) results[m] = p; } catch (Exception x) { m.Not = x is OptimizerAbortException ? x.Message : x.ToString(); } });
            ProgramCache.End(); Time("programs made");

            var assets = new Dictionary<AbstractSerializedUdonProgramAsset, SerializedUdonProgramAsset>();
            foreach (var kv in results)
            {
                AbstractSerializedUdonProgramAsset was = kv.Key.Asset.SerializedProgramAsset; string no = Differs(programs[kv.Key].program, kv.Value); if (no != null) { kv.Key.Not = no; kv.Key.Scene = null; continue; }
                var made = ScriptableObject.CreateInstance<SerializedUdonProgramAsset>(); made.name = was.name; made.StoreProgram(kv.Value, was.GetNetworkCallingMetadata()); if (Differs(kv.Value, made.RetrieveProgram()) is string bad) { kv.Key.Not = "not the same after storing: " + bad; kv.Key.Scene = null; UnityEngine.Object.DestroyImmediate(made); continue; }
                assets[was] = made;
            }
            foreach (UdonBehaviour u in here)
            {
                var a = (AbstractSerializedUdonProgramAsset)Serialized.GetValue(u); if (a != null && assets.TryGetValue(a, out SerializedUdonProgramAsset n)) { Serialized.SetValue(u, n); EditorUtility.SetDirty(u); swapped++; }
            }
            Time("programs stored");
            Debug.Log("[Optimizer] scene: " + used.Sum(m => m.Facts.Count) + " fields of " + used.Count(m => m.Facts.Count > 0) + " programs are fixed, " + assets.Count + " programs changed for " + swapped + " objects. Seconds: " + string.Join(", ", times));
            return facts;
        }

        private static OptimizerContext Context(Made m) { var c = new OptimizerContext(m.Original.Emit); new UdonSharpOptimizer.Passes.InitializeContextPass().Execute(c); return c; }

        private static IUdonProgram Make(Made m, IUdonProgram ordinary, OptimizerSettings set)
        {
            m.Original.PutBack(); OptimizerContext c = Context(m); c.RememberTables();
            if (!Optimizer.Whole(c, set, m.Facts)) throw new OptimizerAbortException("the optimizer does not understand it with the scene's values");
            AssemblyModule module = m.Original.Emit.Module; IUdonProgram p = CompilerUdonInterface.Assemble(module.BuildUasmStr(), module.GetHeapSize());
            foreach (Value v in module.RootTable.GetAllUniqueChildValues())
            {
                uint at = p.SymbolTable.GetAddressFromSymbol(v.UniqueID);
                // fields have got their first values from the class itself: they are taken from the ordinary program
                if (v.AssociatedSymbol is FieldSymbol && ordinary.SymbolTable.TryGetAddressFromSymbol(v.UniqueID, out uint from)) p.Heap.SetHeapVariable(at, ordinary.Heap.GetHeapVariable(from), ordinary.Heap.GetHeapVariableType(from));
                else if (v.DefaultValue != null) p.Heap.SetHeapVariable(at, v.DefaultValue, v.UdonType.SystemType);
            }
            m.Scene = Instructions(module); List<MethodDebugInfo> d = DebugInfos(m.Original.Emit.DebugInfo); m.SceneLines = d == null ? null : new List<MethodDebugInfo>(d); m.SceneNotes = c.Notes; return p;
        }

        /// <summary>Everything others can see of a program has to be the same: fields and their first values, events, what is synced and in which order. Null if it is.</summary>
        private static string Differs(IUdonProgram a, IUdonProgram b)
        {
            if (b == null) return "it cannot be read back"; if (a.UpdateOrder != b.UpdateOrder) return "the order of execution";
            if (!a.EntryPoints.GetExportedSymbols().SequenceEqual(b.EntryPoints.GetExportedSymbols())) return "the events or their order"; // network events are sent as numbers made in this order
            if (!a.SymbolTable.GetExportedSymbols().OrderBy(s => s, StringComparer.Ordinal).SequenceEqual(b.SymbolTable.GetExportedSymbols().OrderBy(s => s, StringComparer.Ordinal))) return "the public fields";
            string Sync(IUdonProgram p) => string.Join(";", p.SyncMetadataTable.GetAllSyncMetadata().Select(s => s.Name + ":" + string.Join(",", s.Properties.Select(q => q.Name + " " + q.InterpolationAlgorithm)))); if (Sync(a) != Sync(b)) return "what is synced";
            foreach (string s in a.SymbolTable.GetSymbols())
            {
                if (s.StartsWith("__", StringComparison.Ordinal) && !s.EndsWith("__param", StringComparison.Ordinal) && !s.EndsWith("__ret", StringComparison.Ordinal) && !s.StartsWith("__refl_", StringComparison.Ordinal)) continue;
                if (!b.SymbolTable.HasAddressForSymbol(s)) return "the variable " + s; if (a.SymbolTable.GetSymbolType(s) != b.SymbolTable.GetSymbolType(s)) return "the type of " + s;
                object x = a.Heap.GetHeapVariable(a.SymbolTable.GetAddressFromSymbol(s)), y = b.Heap.GetHeapVariable(b.SymbolTable.GetAddressFromSymbol(s));
                if (x == null != (y == null) || x != null && (x.GetType() != y.GetType() || Facts.Plain(x) && Facts.Show(x) != Facts.Show(y) || x is Array q && q.Length != ((Array)y).Length)) return "the first value of " + s;
            }
            return null;
        }

        /// <summary>A program that UdonSharp did not make in this compile: it may be there as long as it writes no variable of others.</summary>
        private static string Foreign(AbstractSerializedUdonProgramAsset a, string on)
        {
            IUdonProgram p = a.RetrieveProgram(); if (p == null) return "the program on " + on + " cannot be read"; byte[] b = p.ByteCode;
            for (int i = 0; i + 4 <= b.Length;)
            {
                uint R(int k) => (uint)(b[k] << 24 | b[k + 1] << 16 | b[k + 2] << 8 | b[k + 3]); uint op = R(i); if (op == 6 && p.Heap.TryGetHeapVariable(R(i + 4), out string s) && (s.Contains(".__SetProgramVariable__") || s.IndexOf(SceneFacts.Receiver, 1, StringComparison.Ordinal) > 0 && s.Contains("SystemString") && !SceneFacts.JustCalls.Any(c => s.Contains(".__" + c + "__")))) return "the program on " + on + " is not from UdonSharp and writes variables by name"; i += op == 0 || op == 2 || op == 9 ? 4 : 8;
            }
            return null;
        }
    }
}
