using System;
using System.Collections.Generic;
using UnityEngine;

namespace UdonSharpOptimizer.Global
{
    /// <summary>The whole-program optimizer: control flow graph, data flow, then code again. Leaves the module as it was if anything is not understood.</summary>
    internal static class GlobalPass
    {
        internal static bool Execute(OptimizerContext context, OptimizerSettings set, Facts facts = null)
        {
            Program p; long t = Clock.Now, all = t;
            try
            {
                p = Program.Build(context); if (p.ReturnJump == null || p.Methods.Count == 0) { context.Refused = "It has no code that runs by itself, so there is nothing to optimize: it holds only fields, constants or static functions. A static function is compiled into each script that calls it, and is optimized there."; return false; } facts?.Apply(p);
                Flow.Clean(p); Passes.Pin(p); Flow.Summaries(p);
                Clock.Add("build", ref t); if (set.GlobalInline) Passes.Inline(p, set); Clock.Add("inline", ref t);
                if (set.EnableTCO) Passes.DirectExit(p);
                Liveness live = null;
                for (int round = 0; round < 12; round++)
                {
                    int n = 0; Flow.Summaries(p);
                    if (set.GlobalPropagate) foreach (Method m in p.Methods) { var f = new Propagate(p, set) { Live = live }; f.Run(m); n += f.Changes; }
                    Clock.Add("propagate", ref t); Flow.Clean(p); Clock.Add("clean", ref t);
                    if (set.GlobalDeadCode) { n += Passes.RemoveDead(p, out live); n += Passes.StoreDirect(p, live); } Clock.Add("dead code", ref t);
                    if (set.GlobalUnroll && round >= 1 && round <= 6) n += Unroll.Run(p, set); Clock.Add("unroll", ref t);
                    if (set.GlobalRanges && round >= 1) n += Ranges.Run(p); Clock.Add("ranges", ref t);
                    if (set.GlobalPack && round >= 1 && round <= 8) n += Parts.Run(p); Clock.Add("parts", ref t);
                    if (set.GlobalStrings && round == 1) n += Strings.Run(p, set);
                    if (set.GlobalLoops && round > 0) n += Hoist.Run(p, set); Clock.Add("loops", ref t);
                    if (set.GlobalShare && round >= 1) n += Passes.Coalesce(p, false); Clock.Add("share", ref t);
                    live = new Liveness(p); Clock.Add("liveness", ref t); Clock.Add("rounds", ref t);
                    if (n == 0) break;
                }
                if (set.GlobalBulk && Bulk.Run(p) > 0) { Flow.Summaries(p); live = new Liveness(p); }
                if (set.GlobalChains && Chains.Run(p, Math.Max(3, set.GlobalChainLength)) > 0) { Flow.Summaries(p); live = new Liveness(p); }
                if (set.GlobalSink) for (int k = 0; k < 3 && Sink.Run(p) > 0; k++) if (set.GlobalDeadCode) Passes.RemoveDead(p, out live);
                foreach (Method m in p.Methods) Passes.Loops(m);
                Clock.Add("bulk, chains, sink", ref t); if (set.GlobalShare) Passes.Coalesce(p, true); Clock.Add("last share", ref t);
                Flow.Clean(p); foreach (Method m in p.Methods) Passes.Loops(m);
            }
            catch (Exception ex)
            {
                Debug.LogWarning($"[Optimizer] {context.ModuleEmitContext.EmitType} not taken as a whole: {(ex is OptimizerAbortException ? ex.Message : ex.ToString())}");
                context.Refused = "The whole-program optimizer did not understand this in it: " + (ex is OptimizerAbortException ? ex.Message : ex.GetType().Name + ", " + ex.Message) + ". The older, simpler passes were used."; context.RestoreTables(); context.Notes.Clear(); return false;
            }
            new Emitter(p, set).Run(); Clock.Add("emit", ref t); Clock.Add("program " + context.ModuleEmitContext.EmitType, ref all);
            Optimizer.AddGlobalCounters(context);
            return true;
        }
    }
}
