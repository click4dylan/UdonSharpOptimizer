using System;
using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// "for (int k = 0; k < 4; k++) ..." with a small fixed number of turns: the turns one after the other. The counter, its test and its branch are gone,
    /// and what depends on it is worked out at compile time. Nothing but copies: the operations and their order stay the same.
    /// How many turns there are is certain: the counter starts from a constant, only the one step changes it, and no other program can get at it.
    /// </summary>
    internal static class Unroll
    {
        private const int Most = 16;

        public static int Run(Program p, OptimizerSettings set)
        {
            int all = 0; foreach (Block b in p.AllBlocks()) all += 1 + b.Ops.Count; int budget = Math.Max(300, all / 3), n = 0; Flow.Summaries(p); var live = new Liveness(p);
            var passed = new HashSet<int>(); foreach (Method m in p.Methods) { foreach (int s in m.Parameters) passed.Add(s); if (m.Result >= 0) passed.Add(m.Result); }
            foreach (Method m in p.Methods)
            {
                var tried = new HashSet<Block>();
                for (int again = 0; again < 30; again++)
                {
                    List<LoopInfo> loops = LoopFinder.Find(m); loops.Sort((a, b) => a.Body.Count != b.Body.Count ? a.Body.Count.CompareTo(b.Body.Count) : a.Head.Index.CompareTo(b.Head.Index)); bool did = false;
                    foreach (LoopInfo l in loops)
                    {
                        if (!tried.Add(l.Head)) continue; bool inner = true; foreach (LoopInfo o in loops) if (o != l && l.Body.Contains(o.Head) && !tried.Contains(o.Head)) inner = false;
                        if (!inner) { tried.Remove(l.Head); continue; }
                        bool old = true; foreach (Block b in l.Body) if (!live.In.ContainsKey(b)) old = false; if (!old) continue; // written out just now inside: the next round
                        uint origin = l.Head.Origin; if (!One(p, m, l, set.GlobalUnrollSize, live, passed, ref budget)) continue; p.Note(Kind.WrittenOut, origin, 0); Flow.Reach(m); n++; did = true; break;
                    }
                    if (!did) break;
                }
            }
            if (n > 0) { Flow.Clean(p); Flow.Summaries(p); }
            return n;
        }

        private static bool One(Program p, Method m, LoopInfo l, int size, Liveness live, HashSet<int> passed, ref int budget)
        {
            Block h = l.Head; if (h == m.Entry || h.Term != TermKind.Branch || h.Ops.Count != 1 || l.Body.Contains(h.Next) == l.Body.Contains(h.Else)) return false;
            Op test = h.Ops[0]; if (test.Kind != OpKind.Extern || test.X.Module != "SystemInt32" || test.X.N != 3 || test.Out != h.Cond || h.Cond == test.A[0] || h.Cond == test.A[1]) return false;
            bool first = Whole(p, test.A[1], out int bound); if (!first && !Whole(p, test.A[0], out bound)) return false; int i = first ? test.A[0] : test.A[1]; if (!p.Slots[i].Free || p.Slots[i].Type != "SystemInt32") return false;
            int ops = 0, steps = 0, step = 0; bool always = false;
            foreach (Block b in l.Body)
            {
                if (b.Tags.Count > 0 || b.PushExit || b.Term == TermKind.Switch) return false; ops += 1 + b.Ops.Count;
                foreach (Op op in b.Ops)
                {
                    if (op.Kind == OpKind.Call) { if (Bits.Has(op.Callee.Written, i)) return false; continue; }
                    for (int k = 0; k < op.A.Length; k++) if (op.Kind == OpKind.Extern && (op.Writes >> k & 1) != 0 && op.A[k] == i) return false;
                    if (!op.HasOut || op.Out != i) continue;
                    if (++steps > 1 || op.Kind != OpKind.Extern || op.X.Module != "SystemInt32" || op.X.N != 3) return false;
                    if (op.X.Name == "op_Addition" && (op.A[0] == i && Whole(p, op.A[1], out step) || op.A[1] == i && Whole(p, op.A[0], out step))) { }
                    else if (op.X.Name == "op_Subtraction" && op.A[0] == i && Whole(p, op.A[1], out step)) step = unchecked(-step);
                    else return false;
                    always = l.Always.Contains(b);
                }
            }
            if (steps != 1 || !always) return false;
            // where it begins, whoever comes
            var from = new List<Block>(); int start = 0; foreach (Block q in m.Blocks) { if (l.Body.Contains(q)) continue; bool into = false; foreach (Block s in q.Succ()) if (s == h) into = true; if (into) from.Add(q); }
            for (int f = 0; f < from.Count; f++)
            {
                bool found = false; int v = 0; List<Op> o = from[f].Ops;
                for (int k = o.Count - 1; k >= 0 && !found; k--)
                {
                    Op op = o[k]; if (op.Kind == OpKind.Call) { if (Bits.Has(op.Callee.Written, i)) return false; continue; }
                    for (int a = 0; a < op.A.Length; a++) if (op.Kind == OpKind.Extern && (op.Writes >> a & 1) != 0 && op.A[a] == i) return false;
                    if (op.HasOut && op.Out == i) { if (op.Kind != OpKind.Copy || !Whole(p, op.A[0], out v)) return false; found = true; }
                }
                if (!found || f > 0 && v != start) return false; start = v;
            }
            if (from.Count == 0) return false;
            bool stay = l.Body.Contains(h.Next); int turns = 0; int x = start; while (turns <= Most && Holds(test.X.Name, first ? x : bound, first ? bound : x, out bool known) == stay) { if (!known) return false; turns++; x = unchecked(x + step); }
            if (turns == 0 || turns > Most || turns * ops > (turns <= 4 ? size * 2 : size) || turns * ops > budget) return false; budget -= turns * ops;

            // the tests are still made, in case somebody reads their outcome; where they lead is known
            Block inside = stay ? h.Next : h.Else, outside = stay ? h.Else : h.Next, next = p.NewBlock(m); next.Index = h.Index; next.Ops.Add(test.Clone()); next.Term = TermKind.Goto; next.Next = outside; next.Origin = h.Origin;
            // what lives within one turn only gets a place of its own in each copy: then a later copy can see that an earlier one has worked the same out
            var own = new List<int>(); bool calls = false; var seen = new HashSet<int>();
            foreach (Block b in l.Body) foreach (Op op in b.Ops) { if (op.Kind == OpKind.Call) calls = true; else if (op.HasOut && op.Out != i && seen.Add(op.Out) && p.Slots[op.Out].Free && !passed.Contains(op.Out) && !Bits.Has(live.In[h], op.Out)) own.Add(op.Out); }
            if (calls) own.Clear(); foreach (Block b in l.Body) foreach (Block s in b.Succ()) if (!l.Body.Contains(s)) own.RemoveAll(q => !live.In.ContainsKey(s) || Bits.Has(live.In[s], q)); if (own.Count > 40) own.Clear();
            for (int t = 0; t < turns; t++)
            {
                var place = new Dictionary<int, int>(); if (t > 0) foreach (int s in own) place[s] = p.NewSlot(s, "opt");
                var map = new Dictionary<Block, Block>(); foreach (Block b in l.Body) { Block c = p.NewBlock(m); c.Index = b.Index; map[b] = c; } Block To(Block b) => b == null ? null : b == h ? next : map.TryGetValue(b, out Block c) ? c : b;
                foreach (var kv in map) { Block b = kv.Key, c = kv.Value; foreach (Op op in b.Ops) { Op q = op.Clone(); if (q.A != null) for (int k = 0; k < q.A.Length; k++) if (place.TryGetValue(q.A[k], out int r)) q.A[k] = r; c.Ops.Add(q); } c.Term = b.Term; c.Cond = b.Term == TermKind.Branch && place.TryGetValue(b.Cond, out int d) ? d : b.Cond; c.Origin = b.Origin; c.Next = To(b.Next); c.Else = To(b.Else); }
                Block into2 = To(inside); next = map[h]; next.Term = TermKind.Goto; next.Next = into2; next.Else = null;
            }
            foreach (Block q in from) q.Retarget(h, next);
            return true;
        }

        private static bool Whole(Program p, int s, out int v) { v = 0; if (!p.Slots[s].Const || !(p.Slots[s].Default is int k)) return false; v = k; return true; }
        private static bool Holds(string name, int a, int b, out bool known)
        {
            known = true;
            switch (name)
            {
                case "op_LessThan": return a < b; case "op_LessThanOrEqual": return a <= b; case "op_GreaterThan": return a > b; case "op_GreaterThanOrEqual": return a >= b; case "op_Inequality": return a != b; case "op_Equality": return a == b;
                default: known = false; return true;
            }
        }
    }
}
