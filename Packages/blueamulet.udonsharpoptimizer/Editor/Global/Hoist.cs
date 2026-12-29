using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    /// <summary>Work that gives the same in every turn of a loop is done once, before it.</summary>
    internal static class Hoist
    {
        // numbers and vectors only: worth a try before the loop even if not every turn needs them. Strings make garbage
        private static bool Cheap(string m) => m == "SystemInt32" || m == "SystemSingle" || m == "SystemBoolean" || m == "UnityEngineMathf" || m == "UnityEngineVector3" || m == "UnityEngineVector2" || m == "UnityEngineVector4" || m == "UnityEngineQuaternion" || m == "SystemConvert" || m == "SystemUInt32" || m == "SystemDouble";

        /// <summary>A division of whole numbers by a constant that is neither 0 nor -1: it cannot fail.</summary>
        internal static bool Divides(Program p, Op op) => op.Kind == OpKind.Extern && op.X.Fx == Fx.PureThrows && op.X.N == 3 && op.X.Module == "SystemInt32" && (op.X.Name == "op_Division" || op.X.Name == "op_Remainder") && p.Slots[op.A[1]].Const && p.Slots[op.A[1]].Default is int d && d != 0 && d != -1;

        // no field of the name that is read by it is written in the loop: the other program could be this one
        private static bool Foreign(Program p, Op op, HashSet<int> written)
        {
            if (op.A.Length != 3 || !p.Slots[op.A[1]].Const || !(p.Slots[op.A[1]].Default is string name)) return false;
            foreach (int s in written) if (s < p.Slots.Count && p.Slots[s].Name == name) return false; return true;
        }

        public static int Run(Program p, OptimizerSettings set)
        {
            int n = 0;
            foreach (Method m in p.Methods)
            {
                Passes.Loops(m); List<LoopInfo> loops = LoopFinder.Find(m); if (loops.Count == 0) continue; var pred = LoopFinder.Predecessors(m);
                loops.Sort((a, b) => a.Body.Count != b.Body.Count ? a.Body.Count.CompareTo(b.Body.Count) : a.Head.Index.CompareTo(b.Head.Index));
                foreach (LoopInfo l in loops)
                {
                    if (l.Head == m.Entry || l.Head.Tags.Count > 0) continue; bool quiet = true, arrays = false, world = false; var written = new HashSet<int>(); var made = new Dictionary<int, int>();
                    foreach (Block b in l.Body)
                        foreach (Op op in b.Ops)
                        {
                            if (op.Kind == OpKind.Call) { if (op.Callee.Barrier || op.Callee.Clock) quiet = false; arrays |= op.Callee.WritesArrays; world |= op.Callee.WritesWorld; foreach (int s in Bits.Each(op.Callee.Written)) written.Add(s); continue; }
                            if (op.HasOut) { written.Add(op.Out); made.TryGetValue(op.Out, out int c); made[op.Out] = c + 1; }
                            if (op.Kind != OpKind.Extern) continue; if (op.X.Fx == Fx.Barrier || op.X.Clock) quiet = false; if (op.X.WritesArrays) arrays = true; if (op.X.Moves) world = true;
                            for (int k = 0; k < op.A.Length; k++) if ((op.Writes >> k & 1) != 0) written.Add(op.A[k]);
                        }
                    if (!quiet) continue;
                    var moved = new List<Op>(); int always = 0; foreach (Block b in l.Always) foreach (Op op in b.Ops) if (op.Kind == OpKind.Extern) always++; int guesses = System.Math.Max(4, always * 2);
                    foreach (Block b in new List<Block>(l.Body))
                    {
                        bool first = b == l.Head;
                        for (int i = 0; i < b.Ops.Count; i++)
                        {
                            Op op = b.Ops[i];
                            // a field that was written before it must be written still if it fails
                            bool seen = op.HasOut && p.Slots[op.Out].Shared; if (op.Kind == OpKind.Extern) for (int k = 0; k < op.A.Length; k++) if ((op.Writes >> k & 1) != 0 && p.Slots[op.A[k]].Shared) seen = true;
                            if (op.Kind != OpKind.Extern || !op.HasOut || op.Writes != 0) { if (!op.Quiet || seen) first = false; continue; }
                            // before the loop it may only be done if it cannot fail, or if the loop does it first of all in any case
                            bool can = (op.X.Fx == Fx.Pure || Divides(p, op)) && (l.Always.Contains(b) || guesses > 0 && b.Loop == l.Head.Loop && Cheap(op.X.Module)) || first && (op.X.Fx == Fx.PureThrows || op.X.Fx == Fx.ReadArray && !arrays || op.X.Fx == Fx.ReadWorld && (!world || !op.X.Place) || op.X.Fx == Fx.ReadFrame || op.X.Fx == Fx.ReadProgram && Foreign(p, op, written));
                            if (can) for (int k = 0; k < op.InCount; k++) if (written.Contains(op.A[k])) { can = false; break; }
                            if (!can) { if (!op.Quiet || seen) first = false; continue; }
                            if (!l.Always.Contains(b)) guesses--; int o = op.Out, t = p.NewSlot(o, "opt"); Op up = op.Clone(); up.A[up.A.Length - 1] = t; moved.Add(up); b.Ops[i] = Op.Copy(t, o, op.Origin); n++; p.Note(Kind.BeforeLoop, op.Origin, Price.Of(p, op)); if (seen) first = false;
                        }
                    }
                    if (moved.Count == 0) continue;
                    Block pre = p.NewBlock(m); pre.Index = l.Head.Index; pre.Loop = System.Math.Max(0, l.Head.Loop - 1); pre.Term = TermKind.Goto; pre.Next = l.Head; pre.Origin = moved[0].Origin; pre.Ops.AddRange(moved);
                    foreach (Block q in pred[l.Head]) if (!l.Body.Contains(q)) q.Retarget(l.Head, pre);
                    pred = LoopFinder.Predecessors(m);
                }
            }
            if (n > 0) { Flow.Clean(p); Flow.Summaries(p); }
            return n;
        }
    }
}
