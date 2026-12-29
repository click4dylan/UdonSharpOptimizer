using HarmonyLib;
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using UdonSharp;
using UdonSharp.Compiler;
using UdonSharpEditor;
using UnityEditor;
using UnityEngine;
using VRC.SDKBase;
using VRC.Udon;
using VRC.Udon.ClientBindings.Interfaces;
using VRC.Udon.Common.Delegates;
using VRC.Udon.Common.Interfaces;
using Debug = UnityEngine.Debug;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// The button that measures: play mode with the open scene, a wait until the world has settled, then two windows. In the first one a clock runs around every script (real time, other scripts that it calls not
    /// included); in the second one the source lines are counted. Then play mode ends and the report opens. Nothing of the scene or the programs is changed, and nothing of this is in play mode otherwise.
    /// </summary>
    [InitializeOnLoad]
    internal static class Measure
    {
        internal const string File_ = Compiled.Folder + "/measure.tsv"; private const string Flag = "UdonOptimizer.Measure"; private const float Settle = 8, TimeWindow = 15, CountWindow = 12, GiveUp = 180;

        static Measure()
        {
            if (SessionState.GetString(Flag, "") == "play" && EditorApplication.isPlayingOrWillChangePlaymode) Install();
            else if (SessionState.GetString(Flag, "") == "done" && !EditorApplication.isPlayingOrWillChangePlaymode) EditorApplication.delayCall += Finish;
            else if (!EditorApplication.isPlayingOrWillChangePlaymode) SessionState.EraseString(Flag); // play mode was left by hand: the next one is an ordinary one
        }

        internal static void Start()
        {
            if (EditorApplication.isPlayingOrWillChangePlaymode) { Say("Please leave play mode first."); return; }
            if (EditorApplication.isCompiling || EditorUtility.scriptCompilationFailed) { Say("The scripts are compiling or have errors. Please try again when they are ready."); return; }
            if (UnityEngine.Object.FindObjectsByType<VRC_SceneDescriptor>(FindObjectsInactive.Include, FindObjectsSortMode.None).Length == 0) { Say("Please open the world's scene first."); return; }
            SessionState.SetString(Flag, "play"); Install(); EditorApplication.EnterPlaymode();
        }
        private static void Say(string s) { Debug.Log("[Optimizer] " + s); if (!Application.isBatchMode) EditorUtility.DisplayDialog("Measure the scripts", s, "OK"); }

        // ------------------------------------------------------------------ in play mode

        private static Harmony harmony; private static readonly List<Clocked> All = new List<Clocked>(); private static bool timing, counting; private static int phase, frames, from; private static double began, since; private static int depth; private static long child;
        private static int timedFrames, countedFrames; private static double timedSeconds; private static readonly FieldInfo Client = AccessTools.Field(typeof(UdonManager), "_udonClientInterface"), Vm = AccessTools.Field(typeof(UdonBehaviour), "_udonVM");

        private static void Install()
        {
            if (harmony != null) return; All.Clear(); timing = counting = false; phase = 0; began = EditorApplication.timeSinceStartup;
            harmony = new Harmony("blueamulet.udonsharpoptimizer.measure"); harmony.Patch(AccessTools.Method(typeof(UdonManager), nameof(UdonManager.ConstructUdonVM)), null, new HarmonyMethod(typeof(Measure), nameof(Wrap)));
            EditorApplication.update += Tick; EditorApplication.playModeStateChanged += Changed;
        }
        private static void Uninstall() { if (harmony == null) return; harmony.UnpatchAll(harmony.Id); harmony = null; EditorApplication.update -= Tick; EditorApplication.playModeStateChanged -= Changed; timing = counting = false; All.Clear(); }
        private static void Wrap(UdonManager __instance, ref IUdonVM __result) { if (__result != null) { var c = new Clocked(__result, Client.GetValue(__instance) as IUdonWrapperFactory); All.Add(c); __result = c; } }

        // (without a reload of the scripts on entering and leaving play mode nothing runs the constructor again)
        private static void Changed(PlayModeStateChange s)
        {
            if (s != PlayModeStateChange.EnteredEditMode) return; Uninstall(); if (SessionState.GetString(Flag, "") == "done") EditorApplication.delayCall += Finish; else SessionState.EraseString(Flag);
        }

        private static void Tick()
        {
            double now = EditorApplication.timeSinceStartup;
            if (!EditorApplication.isPlaying) { if (now - began > GiveUp) { SessionState.EraseString(Flag); Uninstall(); } return; }
            if (Time.frameCount == frames) return; frames = Time.frameCount;
            try
            {
                if (now - began > GiveUp) throw new Exception("the world did not get ready in " + GiveUp + " seconds");
                switch (phase)
                {
                    case 0: if (Networking.LocalPlayer == null || All.Count == 0) return; phase = 1; since = now; return;
                    case 1: if (now - since < Settle) return; GC.Collect(); timing = true; phase = 2; since = now; from = frames; return;
                    case 2:
                        if (now - since < TimeWindow || frames - from < 60) return; timing = false; timedFrames = frames - from; timedSeconds = now - since;
                        foreach (Clocked c in All) c.Count(); counting = true; phase = 3; since = now; from = frames; return;
                    case 3: if (now - since < CountWindow || frames - from < 30) return; counting = false; countedFrames = frames - from; Write(); SessionState.SetString(Flag, "done"); phase = 4; EditorApplication.ExitPlaymode(); return;
                }
            }
            catch (Exception x) { timing = counting = false; phase = 4; SessionState.EraseString(Flag); Debug.LogWarning("[Optimizer] the scripts could not be measured: " + x); EditorApplication.ExitPlaymode(); }
        }

        private static void Finish() { SessionState.EraseString(Flag); Uninstall(); Page.Open(); }

        private static void Write()
        {
            string N(double v, string f) => v.ToString(f, CultureInfo.InvariantCulture); string Clean(string s) => (s ?? "").Replace('\t', ' ').Replace('\r', ' ').Replace('\n', ' ').Trim();
            var o = new List<string> { string.Join("\t", "H", DateTime.Now.ToString("yyyy-MM-dd HH:mm", CultureInfo.InvariantCulture), Clean(UnityEngine.SceneManagement.SceneManager.GetActiveScene().name), timedFrames, N(timedSeconds, "F1"), countedFrames, EditorUserBuildSettings.activeBuildTarget) };
            double ms = 1000.0 / Stopwatch.Frequency / timedFrames; var files = new Dictionary<string, string[]>();
            foreach (var g in UnityEngine.Object.FindObjectsByType<UdonBehaviour>(FindObjectsInactive.Include, FindObjectsSortMode.None).Select(u => (u, vm: Vm.GetValue(u) as Clocked)).Where(x => x.vm != null).GroupBy(x => x.u.programSource != null ? x.u.programSource.name : "(" + x.u.name + ")"))
            {
                long own = 0, calls = 0; int busy = 0; var entries = new Dictionary<string, long>();
                foreach (var x in g) { if (x.vm.Per.Count > 0) busy++; foreach (var e in x.vm.Per) { own += e.Value.own; calls += e.Value.calls; string n = x.vm.Entry(e.Key); entries.TryGetValue(n, out long was); entries[n] = was + e.Value.own; } }
                if (calls == 0) continue;
                o.Add(string.Join("\t", "P", Clean(g.Key), busy, N(own * ms, "F5"), N((double)calls / timedFrames, "F2"), string.Join(" ", entries.OrderByDescending(e => e.Value).Take(4).Select(e => e.Key + "=" + N(e.Value * ms, "F5")))));
                // the counted lines of a script: every copy has the same program
                var asset = g.First().u.programSource as UdonSharpProgramAsset; if (asset == null) continue; AssemblyDebugInfo info; try { info = UdonSharpEditorCache.Instance.GetDebugInfo(asset, UdonSharpEditorCache.DebugInfoType.Editor); } catch (Exception) { continue; } if (info == null) continue;
                var lines = new Dictionary<(string file, int line), (double ns, double runs)>(); double all = 0; Counter first = g.Select(x => x.vm.Counted).FirstOrDefault(c => c != null); if (first == null) continue; var sum = new ulong[first.Counts.Length];
                foreach (var x in g) if (x.vm.Counted != null && x.vm.Counted.Counts.Length == sum.Length) for (int i = 0; i < sum.Length; i++) sum[i] += x.vm.Counted.Counts[i];
                for (int i = 0; i < sum.Length; i += first.Size(i))
                {
                    if (sum[i] == 0) continue; double ns = first.Price(i) * sum[i] / countedFrames; all += ns; info.GetPositionFromProgramCounter(i * 4, out string file, out _, out int line, out _); if (string.IsNullOrEmpty(file)) continue;
                    lines.TryGetValue((file, line + 1), out var was); lines[(file, line + 1)] = (was.ns + ns, Math.Max(was.runs, (double)sum[i] / countedFrames));
                }
                foreach (var l in lines.OrderByDescending(l => l.Value.ns).Take(5))
                {
                    if (!files.TryGetValue(l.Key.file, out string[] t)) { try { t = System.IO.File.ReadAllLines(l.Key.file); } catch (Exception) { t = new string[0]; } files[l.Key.file] = t; }
                    o.Add(string.Join("\t", "L", Clean(g.Key), l.Key.file.Replace('\\', '/'), l.Key.line, N(l.Value.runs, "F2"), N(100 * l.Value.ns / Math.Max(1e-9, all), "F1"), l.Key.line <= t.Length ? Clean(t[l.Key.line - 1]) : ""));
                }
            }
            Directory.CreateDirectory(Compiled.Folder); System.IO.File.WriteAllLines(File_, o); Debug.Log("[Optimizer] measured " + o.Count(l => l.StartsWith("P", StringComparison.Ordinal)) + " scripts over " + timedFrames + " frames, lines counted over " + countedFrames);
        }

        // ------------------------------------------------------------------ the machine under a script

        /// <summary>The SDK's own machine with a clock around it. Only for the counting window the same steps are done by Counter, on the same variables.</summary>
        private sealed class Clocked : IUdonVM
        {
            internal sealed class Acc { public long own, calls; }
            private readonly IUdonVM vm; private readonly IUdonWrapperFactory client; internal readonly Dictionary<uint, Acc> Per = new Dictionary<uint, Acc>(); internal Counter Counted;
            public Clocked(IUdonVM vm, IUdonWrapperFactory client) { this.vm = vm; this.client = client; }
            internal void Count() { IUdonProgram p = vm.RetrieveProgram(); if (p == null || client == null) return; Counted = new Counter(client.GetWrapper(), p) { Pc = vm.GetProgramCounter() }; }
            internal string Entry(uint pc) { IUdonSymbolTable e = RetrieveProgram().EntryPoints; foreach (string s in e.GetSymbols()) if (e.GetAddressFromSymbol(s) == pc) return s; return "(" + pc + ")"; }
            public bool DebugLogging { get => vm.DebugLogging; set => vm.DebugLogging = value; }
            public bool LoadProgram(IUdonProgram p) => vm.LoadProgram(p);
            public IUdonProgram RetrieveProgram() => vm.RetrieveProgram();
            public void SetProgramCounter(uint v) { if (Counted != null) Counted.Pc = v; else vm.SetProgramCounter(v); }
            public uint GetProgramCounter() => Counted != null ? Counted.Pc : vm.GetProgramCounter();
            public IUdonHeap InspectHeap() => vm.InspectHeap();
            public uint Interpret()
            {
                if (Counted != null) return Counted.Interpret(counting); if (!timing) return vm.Interpret();
                uint pc = vm.GetProgramCounter(); long before = child; child = 0; depth++; long t0 = Stopwatch.GetTimestamp();
                try { return vm.Interpret(); }
                finally { long all = Stopwatch.GetTimestamp() - t0; depth--; if (!Per.TryGetValue(pc, out Acc a)) Per[pc] = a = new Acc(); a.own += all - child; a.calls++; child = depth == 0 ? 0 : before + all; }
            }
        }

        /// <summary>The SDK's interpreter written out again, the same steps in the same order, with a count for every instruction.</summary>
        private sealed class Counter
        {
            private sealed class Ext { public UdonExternDelegate Run; public int N; public double Price; }
            private static readonly Dictionary<string, Ext> Known = new Dictionary<string, Ext>();
            public uint Pc; public readonly ulong[] Counts; private readonly uint[] code; private readonly Ext[] ext; private readonly IUdonWrapper wrapper; private readonly IUdonHeap heap; private uint[] stack = new uint[256]; private int size;
            public Counter(IUdonWrapper wrapper, IUdonProgram p)
            {
                this.wrapper = wrapper; heap = p.Heap; byte[] b = p.ByteCode; code = new uint[b.Length / 4]; for (int i = 0; i < code.Length; i++) code[i] = (uint)(b[i * 4] << 24 | b[i * 4 + 1] << 16 | b[i * 4 + 2] << 8 | b[i * 4 + 3]); Counts = new ulong[code.Length]; ext = new Ext[code.Length];
            }
            public int Size(int at) => code[at] == 0 || code[at] == 2 || code[at] == 9 ? 1 : 2;
            public double Price(int at)
            {
                switch (code[at])
                {
                    case 1: return Global.Price.Push; case 4: return Global.Price.Branch; case 5: return Global.Price.Jump; case 6: return ext[at] == null ? 0 : ext[at].Price; case 8: return Global.Price.Indirect;
                    case 9: { Type t = at >= 2 && code[at - 2] == 1 ? heap.GetHeapVariableType(code[at - 1]) : null; return Global.Price.Copy(t == null ? "" : t.FullName.Replace(".", "")); }
                    default: return 0;
                }
            }
            private void Push(uint v) { if (size == stack.Length) Array.Resize(ref stack, size * 2); stack[size++] = v; }
            private uint Pop() { if (size == 0) throw new Exception("the stack is empty"); return stack[--size]; }
            public uint Interpret(bool count)
            {
                while (Pc < 0xFFFFFFF0u && Pc / 4 < code.Length)
                {
                    uint at = Pc / 4; if (count) Counts[at]++;
                    switch (code[at])
                    {
                        case 0: case 7: Pc += (uint)(code[at] == 0 ? 4 : 8); break;
                        case 1: Push(code[at + 1]); Pc += 8; break;
                        case 2: Pop(); Pc += 4; break;
                        case 4: if (!heap.GetHeapVariable<bool>(Pop())) Pc = code[at + 1]; else Pc += 8; break;
                        case 5: Pc = code[at + 1]; break;
                        case 6:
                            Ext e = ext[at];
                            if (e == null)
                            {
                                if (!heap.TryGetHeapVariable(code[at + 1], out string s)) s = heap.GetHeapVariable(code[at + 1]).ToString();
                                if (!Known.TryGetValue(s, out e)) { double price = 60; try { ExternInfo x = ExternInfo.Get(s); price = Global.Price.Extern(x.Module, x.Name, s, x.N) - Global.Price.Push * Math.Max(1, x.N); } catch (Exception) { } Known[s] = e = new Ext { Run = wrapper.GetExternFunctionDelegate(s), N = wrapper.GetExternFunctionParameterCount(s), Price = price }; }
                                ext[at] = e;
                            }
                            // (its arguments stay on the stack while it runs: it may call this script again)
                            e.Run(heap, new Span<uint>(stack, size - e.N, e.N)); size -= e.N; Pc += 8; break;
                        case 8: Pc = heap.GetHeapVariable<uint>(code[at + 1]); break;
                        case 9: uint to = Pop(), what = Pop(); heap.CopyHeapVariable(what, to); Pc += 4; break;
                        default: return 1;
                    }
                }
                return 0;
            }
        }
    }
}
