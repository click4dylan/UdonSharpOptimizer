using System;
using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    internal static class Passes
    {
        /// <summary>Variables whose value has to last while other programs may run, or from one event to the next.</summary>
        public static void Pin(Program p)
        {
            var live = new Liveness(p); var now = new ulong[p.Words]; var pin = new ulong[p.Words];
            foreach (Method m in p.Methods)
            {
                foreach (Block e in m.Exports) Bits.Or(pin, live.In[e]);
                foreach (Block b in m.Blocks)
                {
                    live.Out(b, now);
                    for (int i = b.Ops.Count - 1; i >= 0; i--)
                    {
                        Op op = b.Ops[i];
                        if (op.Kind == OpKind.Extern && op.X.Fx == Fx.Barrier) { if (op.HasOut) Bits.Clear(now, op.Out); Bits.Or(pin, now); }
                        live.Step(op, now);
                    }
                }
            }
            foreach (int s in Bits.Each(pin)) if (p.Slots[s].Private) p.Slots[s].Pinned = true;
        }

        /// <summary>Takes out what gives nothing that is ever looked at.</summary>
        public static int RemoveDead(Program p, out Liveness live)
        {
            int all = 0; live = null;
            for (int round = 0; round < 6; round++)
            {
                live = new Liveness(p); var now = new ulong[p.Words]; int n = 0;
                foreach (Block b in p.AllBlocks())
                {
                    live.Out(b, now);
                    for (int i = b.Ops.Count - 1; i >= 0; i--)
                    {
                        Op op = b.Ops[i];
                        if (op.Quiet)
                        {
                            bool used = op.HasOut && Bits.Has(now, op.Out);
                            for (int k = 0; k < op.A.Length && !used; k++) if ((op.Writes >> k & 1) != 0 && Bits.Has(now, op.A[k])) used = true;
                            if (!used) { b.Ops.RemoveAt(i); n++; continue; }
                        }
                        live.Step(op, now);
                    }
                }
                all += n; if (n == 0) break;
            }
            return all;
        }

        /// <summary>A result that is only made to be copied goes straight to where the copy would put it.</summary>
        public static int StoreDirect(Program p, Liveness live)
        {
            int n = 0; var now = new ulong[p.Words];
            foreach (Block b in p.AllBlocks())
            {
                live.Out(b, now);
                for (int i = b.Ops.Count - 1; i >= 0; i--)
                {
                    Op op = b.Ops[i];
                    if (op.Kind == OpKind.Copy && p.Slots[op.A[0]].Free && !Bits.Has(now, op.A[0]) && op.A[0] != op.A[1])
                    {
                        int t = op.A[0], x = op.A[1], j = i - 1; bool ok = true;
                        for (; j >= 0; j--)
                        {
                            Op q = b.Ops[j]; if (q.HasOut && q.Out == t) break;
                            if (!q.Quiet || Touches(q, t) || Touches(q, x)) { ok = false; break; }
                        }
                        if (ok && j >= 0 && b.Ops[j].Kind == OpKind.Extern && Fits(p, b.Ops[j], t, x))
                        {
                            Op q = b.Ops[j]; bool clash = false; for (int k = 0; k < q.InCount; k++) if (q.A[k] == x && ((q.Writes >> k & 1) != 0 || k == 0 && q.X.Instance && p.Slots[x].System != null && p.Slots[x].System.IsValueType) || q.A[k] == t && (q.Writes >> k & 1) != 0) clash = true;
                            if (!clash) { q.A = (int[])q.A.Clone(); q.A[q.A.Length - 1] = x; b.Ops.RemoveAt(i); n++; if (i >= b.Ops.Count + 1) i = b.Ops.Count; continue; }
                        }
                    }
                    live.Step(op, now);
                }
            }
            return n;
        }
        // the variable gets the same kind of box as the copy would have given it
        private static bool Fits(Program p, Op q, int t, int x)
        {
            Slot a = p.Slots[t], b = p.Slots[x]; if (a.Type == b.Type) return true;
            return q.X.Ret == a.Type && a.System != null && b.System != null; // the copy would have changed the box of x in the same way
        }
        private static bool Touches(Op q, int s) { foreach (int a in q.A) if (a == s) return true; return false; }

        /// <summary>Puts a method's code in place of a call to it.</summary>
        public static int Inline(Program p, OptimizerSettings set)
        {
            int budget = 0, n = 0; foreach (Block b in p.AllBlocks()) budget += b.Ops.Count; budget = Math.Max(60, budget * set.GlobalInlineGrowth / 100);
            for (int round = 0; round < 6; round++)
            {
                Flow.Summaries(p); int did = 0;
                var size = new Dictionary<Method, int>(); var table = new HashSet<Method>(); var leaf = new Dictionary<Method, bool>();
                foreach (Method m in p.Methods) { int s = 0; foreach (Block b in m.Blocks) { s += 1 + b.Ops.Count; if (b.Term == TermKind.Switch) table.Add(m); } size[m] = s; }
                foreach (Method m in new List<Method>(p.Methods))
                {
                    if (m.Recursive) continue;
                    foreach (Block start in new List<Block>(m.Blocks))
                    {
                        Block b = start;
                        for (int i = 0; i < b.Ops.Count; i++)
                        {
                            Op op = b.Ops[i]; if (op.Kind != OpKind.Call) continue; Method c = op.Callee; if (c.Recursive || c == m) continue;
                            bool only = c.Calls == 1 && !c.Exported; int s = size[c];
                            if (table.Contains(c) && !only) continue;
                            if (!only && s > 4 && (s > set.GlobalInlineSize || budget < s)) continue; // up to that size the call itself is longer
                            if (!only && s > 4) budget -= s;
                            p.Note(Kind.Inlined, op.Origin, Price.Of(p, op), c.Name); b = Put(p, m, b, i, c); i = -1; did++; size[m] += s; if (table.Contains(c)) table.Add(m);
                        }
                    }
                }
                n += did; Flow.Clean(p); if (did == 0) break;
            }
            Flow.Summaries(p); return n;
        }

        private static Block Put(Program p, Method m, Block b, int i, Method c)
        {
            Block rest = p.NewBlock(m); rest.Index = b.Index; rest.Ops.AddRange(b.Ops.GetRange(i + 1, b.Ops.Count - i - 1)); rest.Term = b.Term; rest.Cond = b.Cond; rest.Next = b.Next; rest.Else = b.Else; rest.Table = b.Table; rest.TableValue = b.TableValue; rest.Origin = b.Origin;
            uint origin = b.Ops[i].Origin; b.Ops.RemoveRange(i, b.Ops.Count - i);
            var map = new Dictionary<Block, Block>(); Block To(Block x) => map.TryGetValue(x, out Block y) ? y : null;
            foreach (Block x in c.Blocks) { if (x.Tags.Count > 0 || x.PushExit) continue; Block y = p.NewBlock(m); y.Index = b.Index; map[x] = y; }
            foreach (var kv in map)
            {
                Block x = kv.Key, y = kv.Value; foreach (Op o in x.Ops) { if (o.Kind == OpKind.Call) o.Callee.Calls++; y.Ops.Add(o.Clone()); }
                y.Term = x.Term; y.Cond = x.Cond; y.Origin = x.Origin; y.TableValue = x.TableValue;
                if (x.Term == TermKind.Return) { y.Term = TermKind.Goto; y.Next = rest; continue; }
                if (x.Next != null) y.Next = To(x.Next); if (x.Else != null) y.Else = To(x.Else); if (x.Table != null) y.Table = Array.ConvertAll(x.Table, z => To(z));
            }
            b.Term = TermKind.Goto; b.Next = map[c.Entry]; b.Else = null; b.Table = null; b.TableValue = null; b.Origin = origin;
            return rest;
        }

        /// <summary>Methods that only others start need no return address: they end the program.</summary>
        public static void DirectExit(Program p)
        {
            Flow.Summaries(p);
            foreach (Method m in p.Methods)
            {
                if (m.Calls > 0 || !m.Exported) continue; bool all = true; foreach (Block e in m.Exports) { Block x = e; int g = 0; while (!x.PushExit && x.Term == TermKind.Goto && x != m.Entry && g++ < 9) x = x.Next; if (!x.PushExit) all = false; }
                if (!all) continue;
                foreach (Block b in m.Blocks) { b.PushExit = false; if (b.Term == TermKind.Return) b.Term = TermKind.Exit; }
            }
        }

        // ------------------------------------------------------------------ fewer variables

        /// <summary>Joins the two sides of a copy where they are never needed at once, then lets passing variables of a type share.</summary>
        public static int Coalesce(Program p, bool share)
        {
            int count = p.Slots.Count, words = p.Words, merged = 0; var live = new Liveness(p); var now = new ulong[words];
            var clash = new Dictionary<int, ulong[]>(); ulong[] C(int s) { if (!clash.TryGetValue(s, out ulong[] c)) clash[s] = c = new ulong[words]; return c; }
            var used = new HashSet<int>(); var copies = new List<(int from, int to, int weight)>(); var box = new Dictionary<int, string>(); var weight = new long[count];
            var free = new ulong[words]; foreach (Slot s in p.Slots) if (s.Free && s.Value.UdonType != null) Bits.Set(free, s.Id);
            void Define(int s, int except) { if (!p.Slots[s].Free) return; ulong[] c = C(s); bool had = except >= 0 && Bits.Has(c, except); for (int k = 0; k < words; k++) c[k] |= now[k] & free[k]; Bits.Clear(c, s); if (except >= 0 && !had) Bits.Clear(c, except); }
            foreach (Block b in p.AllBlocks())
            {
                live.Out(b, now); int w = 1; for (int k = 0; k < Math.Min(4, b.Loop); k++) w *= 8;
                if (b.Term == TermKind.Branch || b.Term == TermKind.Switch) { used.Add(b.Cond); weight[b.Cond] += w; }
                for (int i = b.Ops.Count - 1; i >= 0; i--)
                {
                    Op op = b.Ops[i];
                    if (op.Kind != OpKind.Call)
                    {
                        foreach (int s in op.A) { used.Add(s); weight[s] += w; }
                        if (op.HasOut)
                        {
                            int o = op.Out;
                            // a result that nobody reads is still written: it must not hit another variable, nor another result or written argument of the same extern
                            Define(o, op.Kind == OpKind.Copy ? op.A[0] : -1);
                            string t = op.Kind == OpKind.Copy ? null : op.X.Ret; if (op.Kind == OpKind.Copy) copies.Add((op.A[0], op.A[1], w)); else if (t != p.Slots[o].Type) box[o] = "mixed";
                        }
                        if (op.Kind == OpKind.Extern)
                        {
                            for (int k = 0; k < op.A.Length; k++)
                            {
                                bool written = (op.Writes >> k & 1) != 0 || k == 0 && op.X.Instance && p.Slots[op.A[0]].System != null && p.Slots[op.A[0]].System.IsValueType;
                                if (!written) continue; Define(op.A[k], -1);
                                foreach (int s in op.A) if (s != op.A[k] && p.Slots[s].Free && p.Slots[op.A[k]].Free) { Bits.Set(C(op.A[k]), s); Bits.Set(C(s), op.A[k]); }
                            }
                        }
                    }
                    live.Step(op, now);
                }
            }
            // a variable that gets copies from another type changes its box each time: it stays alone
            bool grow = true; while (grow) { grow = false; foreach (var c in copies) if ((p.Slots[c.from].Type != p.Slots[c.to].Type || box.ContainsKey(c.from)) && !box.ContainsKey(c.to)) { box[c.to] = "mixed"; grow = true; } }

            var into = new int[count]; for (int i = 0; i < count; i++) into[i] = i; int Root(int s) { while (into[s] != s) s = into[s] = into[into[s]]; return s; }
            bool Clash(int a, int b) => clash.TryGetValue(a, out ulong[] x) && Bits.Has(x, b) || clash.TryGetValue(b, out ulong[] y) && Bits.Has(y, a);
            void Join(int from, int to)
            {
                into[from] = to; weight[to] += weight[from]; ulong[] t = C(to); if (clash.TryGetValue(from, out ulong[] c)) Bits.Or(t, c);
                foreach (var kv in clash) if (Bits.Has(kv.Value, from)) Bits.Set(kv.Value, to); Bits.Clear(t, to); merged++;
            }
            copies.Sort((a, b) => b.weight != a.weight ? b.weight.CompareTo(a.weight) : a.from != b.from ? a.from.CompareTo(b.from) : a.to.CompareTo(b.to));
            foreach (var c in copies)
            {
                int a = Root(c.from), b = Root(c.to); if (a == b || !p.Slots[a].Free || !p.Slots[b].Free || p.Slots[a].Type != p.Slots[b].Type || box.ContainsKey(a) || box.ContainsKey(b)) continue;
                if (!Clash(a, b)) Join(a, b);
            }
            if (share)
            {
                var byType = new Dictionary<string, List<int>>(); var order = new List<int>(); foreach (int s in used) if (Root(s) == s && p.Slots[s].Free && !box.ContainsKey(s)) order.Add(s);
                order.Sort((a, b) => weight[b] != weight[a] ? weight[b].CompareTo(weight[a]) : a.CompareTo(b));
                foreach (int s in order)
                {
                    if (!byType.TryGetValue(p.Slots[s].Type, out List<int> pool)) byType[p.Slots[s].Type] = pool = new List<int>(); bool done = false;
                    foreach (int t in pool) if (!Clash(s, t)) { Join(s, t); done = true; break; }
                    if (!done) pool.Add(s);
                }
            }
            if (merged == 0) return 0;
            foreach (Block b in p.AllBlocks())
            {
                if (b.Term == TermKind.Branch || b.Term == TermKind.Switch) b.Cond = Root(b.Cond);
                for (int i = 0; i < b.Ops.Count; i++) { Op op = b.Ops[i]; if (op.Kind == OpKind.Call) continue; op.A = Array.ConvertAll(op.A, s => Root(s)); if (op.Kind == OpKind.Copy && op.A[0] == op.A[1]) b.Ops.RemoveAt(i--); }
            }
            foreach (Method m in p.Methods) { if (m.Result >= 0) m.Result = Root(m.Result); }
            return merged;
        }

        /// <summary>Loop depth of every block, by the edges that go back.</summary>
        public static void Loops(Method m)
        {
            foreach (Block b in m.Blocks) b.Loop = 0;
            foreach (var l in LoopFinder.Find(m)) foreach (Block b in l.Body) b.Loop++;
        }
    }

    internal sealed class LoopInfo { public Block Head; public HashSet<Block> Body = new HashSet<Block>(); public List<Block> Back = new List<Block>(); /* blocks every full turn goes through */ public HashSet<Block> Always = new HashSet<Block>(); }

    internal static class LoopFinder
    {
        public static Dictionary<Block, List<Block>> Predecessors(Method m) { var r = new Dictionary<Block, List<Block>>(); foreach (Block b in m.Blocks) r[b] = new List<Block>(); foreach (Block b in m.Blocks) foreach (Block s in b.Succ()) if (!r[s].Contains(b)) r[s].Add(b); return r; }

        /// <summary>Loops whose head is on every way into them.</summary>
        public static List<LoopInfo> Find(Method m)
        {
            List<Block> order = Flow.ReversePostorder(m); var num = new Dictionary<Block, int>(); for (int i = 0; i < order.Count; i++) num[order[i]] = i;
            var pred = Predecessors(m); var idom = new int[order.Count]; for (int i = 0; i < idom.Length; i++) idom[i] = -1;
            var roots = new HashSet<Block>(m.Exports) { m.Entry }; const int Top = -2; foreach (Block r in roots) idom[num[r]] = Top;
            int Meet(int a, int b) { while (a != b) { if (a == Top || b == Top) return Top; if (a > b) a = idom[a]; else b = idom[b]; } return a; }
            bool again = true;
            while (again)
            {
                again = false;
                for (int i = 0; i < order.Count; i++)
                {
                    if (roots.Contains(order[i])) continue; int d = -1;
                    foreach (Block q in pred[order[i]]) { int k = num[q]; if (idom[k] == -1) continue; d = d == -1 ? k : Meet(d, k); }
                    if (d != idom[i]) { idom[i] = d; again = true; }
                }
            }
            bool Dominates(int a, int b) { while (b >= 0) { if (a == b) return true; b = idom[b]; } return false; }
            var loops = new Dictionary<Block, LoopInfo>();
            foreach (Block b in order)
                foreach (Block s in b.Succ())
                {
                    if (!Dominates(num[s], num[b])) continue;
                    if (!loops.TryGetValue(s, out LoopInfo l)) { loops[s] = l = new LoopInfo { Head = s }; l.Body.Add(s); }
                    l.Back.Add(b); var todo = new Stack<Block>(); if (l.Body.Add(b)) todo.Push(b);
                    while (todo.Count > 0) foreach (Block q in pred[todo.Pop()]) if (l.Body.Add(q)) todo.Push(q);
                }
            foreach (LoopInfo l in loops.Values) foreach (Block b in l.Body) { bool all = true; foreach (Block k in l.Back) if (!Dominates(num[b], num[k])) all = false; if (all) l.Always.Add(b); }
            return new List<LoopInfo>(loops.Values);
        }
    }
}
