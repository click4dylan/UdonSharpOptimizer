using System;
using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    internal static class Bits
    {
        public static bool Has(ulong[] b, int i) => (b[i >> 6] >> (i & 63) & 1) != 0;
        public static void Set(ulong[] b, int i) => b[i >> 6] |= 1ul << (i & 63);
        public static void Clear(ulong[] b, int i) => b[i >> 6] &= ~(1ul << (i & 63));
        public static bool Or(ulong[] to, ulong[] from) { ulong d = 0; for (int k = 0; k < from.Length; k++) { ulong v = to[k] | from[k]; d |= v ^ to[k]; to[k] = v; } return d != 0; }
        public static IEnumerable<int> Each(ulong[] b) { for (int k = 0; k < b.Length; k++) { ulong v = b[k]; for (int i = 0; v != 0; i++, v >>= 1) if ((v & 1) != 0) yield return (k << 6) + i; } }
    }

    /// <summary>Bits for each block, found by the block's own number. A block made later is not in it until something is set for it.</summary>
    internal sealed class BlockMap
    {
        private ulong[][] v;
        public BlockMap(Program p) { v = new ulong[p.BlockCount][]; }
        public bool ContainsKey(Block b) => b.Uid < v.Length && v[b.Uid] != null;
        public bool TryGetValue(Block b, out ulong[] x) { x = b.Uid < v.Length ? v[b.Uid] : null; return x != null; }
        public ulong[] this[Block b] { get => (b.Uid < v.Length ? v[b.Uid] : null) ?? throw new KeyNotFoundException(); set { if (b.Uid >= v.Length) System.Array.Resize(ref v, b.Uid + 64); v[b.Uid] = value; } }
    }

    /// <summary>Control flow clean-up, method summaries and liveness over the whole program (a return leads back to every caller).</summary>
    internal static class Flow
    {
        /// <summary>Removes what nothing reaches, joins blocks, skips empty ones; counts predecessors.</summary>
        public static void Clean(Program p)
        {
            bool again = true;
            while (again)
            {
                again = false;
                // methods that can still be started
                var live = new HashSet<Method>(); var todo = new Stack<Method>();
                foreach (Method m in p.Methods) if (m.Exported) { live.Add(m); todo.Push(m); }
                while (todo.Count > 0)
                {
                    Method m = todo.Pop(); Reach(m);
                    foreach (Block b in m.Blocks) foreach (Op op in b.Ops) if (op.Kind == OpKind.Call && live.Add(op.Callee)) todo.Push(op.Callee);
                }
                p.Methods.RemoveAll(m => !live.Contains(m));
                foreach (Method m in p.Methods)
                {
                    foreach (Block b in m.Blocks)
                    {
                        if (b.Term == TermKind.Branch && b.Next == b.Else) { b.Term = TermKind.Goto; b.Else = null; again = true; }
                        foreach (Block s in new List<Block>(b.Succ()))
                        {
                            Block t = s; int n = 0;
                            while (t.Ops.Count == 0 && t.Term == TermKind.Goto && t.Tags.Count == 0 && !t.PushExit && t.Next != t && n++ < 50) t = t.Next;
                            if (t != s && n < 50) { b.Retarget(s, t); again = true; }
                        }
                        if (m.Entry.Ops.Count == 0 && m.Entry.Term == TermKind.Goto && m.Entry.Tags.Count == 0 && !m.Entry.PushExit && m.Entry.Next != m.Entry) { m.Entry = m.Entry.Next; again = true; }
                    }
                    Reach(m);
                    foreach (Block b in m.Blocks)
                    {
                        while (b.Term == TermKind.Goto && b.Next != b && b.Next.Preds == 1 && b.Next != m.Entry && b.Next.Tags.Count == 0 && !b.Next.PushExit && !(b.Tags.Count > 0 && b.PushExit) && b.Next.Mark == 1)
                        {
                            Block n = b.Next; b.Ops.AddRange(n.Ops); b.Term = n.Term; b.Cond = n.Cond; b.Next = n.Next; b.Else = n.Else; b.Table = n.Table; b.TableValue = n.TableValue; b.Origin = n.Origin; n.Mark = 0; n.Term = TermKind.None; again = true;
                        }
                    }
                    if (again) Reach(m);
                }
            }
        }

        /// <summary>Keeps the blocks that can be reached, in their order; Mark = 1, Preds and Pred set. The entry counts one more.</summary>
        public static void Reach(Method m)
        {
            foreach (Block b in m.Blocks) { b.Mark = 0; b.Preds = 0; b.Pred = null; }
            var todo = new Stack<Block>(); var order = new List<Block>();
            void Visit(Block b) { if (b.Mark == 1) return; b.Mark = 1; todo.Push(b); }
            m.Entry.Mark = 0; Visit(m.Entry); foreach (Block e in m.Exports) { e.Mark = 0; Visit(e); }
            m.Entry.Preds++; foreach (Block e in m.Exports) e.Preds++;
            while (todo.Count > 0) { Block b = todo.Pop(); order.Add(b); foreach (Block s in b.Succ()) { if (s.Mark != 1) { s.Preds = 0; Visit(s); } s.Preds++; s.Pred = b; } }
            order.Sort((a, b) => a.Index.CompareTo(b.Index)); m.Blocks = order; foreach (Block b in order) b.Method = m;
        }

        /// <summary>What each method, with everything it calls, may write and do.</summary>
        public static void Summaries(Program p)
        {
            foreach (Method m in p.Methods) { m.Written = new ulong[p.Words]; m.Barrier = m.WritesArrays = m.WritesWorld = m.Recursive = m.Clock = false; m.Calls = 0; }
            foreach (Method m in p.Methods)
                foreach (Block b in m.Blocks)
                    foreach (Op op in b.Ops)
                    {
                        if (op.Kind == OpKind.Call) { op.Callee.Calls++; continue; }
                        if (op.HasOut) Bits.Set(m.Written, op.Out);
                        if (op.Kind != OpKind.Extern) continue;
                        for (int k = 0; k < op.A.Length; k++) if ((op.Writes >> k & 1) != 0) Bits.Set(m.Written, op.A[k]);
                        if (op.X.Fx == Fx.Barrier) m.Barrier = true; if (op.X.Clock) m.Clock = true;
                        if (op.X.WritesArrays) m.WritesArrays = true;
                        if (op.X.Moves) m.WritesWorld = true;
                    }
            bool again = true;
            while (again)
            {
                again = false;
                foreach (Method m in p.Methods)
                    foreach (Block b in m.Blocks)
                        foreach (Op op in b.Ops)
                            if (op.Kind == OpKind.Call)
                            {
                                Method c = op.Callee; again |= Bits.Or(m.Written, c.Written);
                                if (c.Barrier && !m.Barrier) { m.Barrier = true; again = true; } if (c.Clock && !m.Clock) { m.Clock = true; again = true; }
                                if (c.WritesArrays && !m.WritesArrays) { m.WritesArrays = true; again = true; }
                                if (c.WritesWorld && !m.WritesWorld) { m.WritesWorld = true; again = true; }
                            }
            }
            // recursion: a method that reaches itself
            foreach (Method m in p.Methods)
            {
                var seen = new HashSet<Method>(); var todo = new Stack<Method>(); todo.Push(m);
                while (todo.Count > 0 && !m.Recursive)
                    foreach (Block b in todo.Pop().Blocks)
                        foreach (Op op in b.Ops) if (op.Kind == OpKind.Call) { if (op.Callee == m) m.Recursive = true; else if (seen.Add(op.Callee)) todo.Push(op.Callee); }
            }
        }

        public static List<Block> ReversePostorder(Method m)
        {
            var done = new HashSet<Block>(); var order = new List<Block>(); var stack = new Stack<(Block b, IEnumerator<Block> s)>();
            void Go(Block r) { if (!done.Add(r)) return; stack.Push((r, r.Succ().GetEnumerator())); while (stack.Count > 0) { var t = stack.Peek(); if (t.s.MoveNext()) { Block n = t.s.Current; if (done.Add(n)) stack.Push((n, n.Succ().GetEnumerator())); } else { order.Add(t.b); stack.Pop(); } } }
            Go(m.Entry); foreach (Block e in m.Exports) Go(e);
            order.Reverse(); return order;
        }
    }

    internal sealed class Liveness
    {
        private readonly Program p; private readonly int words;
        public readonly BlockMap In;
        private readonly Dictionary<Method, ulong[]> ret = new Dictionary<Method, ulong[]>();
        /// <summary>What others may look at: fields always; at a barrier and at an end also the pinned variables.</summary>
        public readonly ulong[] Seen, SeenAtBarrier;

        public Liveness(Program p)
        {
            this.p = p; words = p.Words; In = new BlockMap(p); Seen = new ulong[words]; SeenAtBarrier = new ulong[words];
            foreach (Slot s in p.Slots) { if (s.Shared) { Bits.Set(Seen, s.Id); Bits.Set(SeenAtBarrier, s.Id); } if (s.Pinned) Bits.Set(SeenAtBarrier, s.Id); }
            var order = new List<Block>(); Inward();
            foreach (Method m in inward)
            {
                ulong[] r = new ulong[words]; ret[m] = r;
                if (m.Exported) { Bits.Or(r, SeenAtBarrier); if (m.Result >= 0) Bits.Set(r, m.Result); }
                var o = Flow.ReversePostorder(m); o.Reverse(); order.AddRange(o); foreach (Block b in o) In[b] = new ulong[words];
            }
            // a block without calls needs its operations looked at only once
            var gen = new BlockMap(p); var kill = new BlockMap(p); bool any = false;
            foreach (Block b in order)
            {
                bool calls = false; foreach (Op op in b.Ops) if (op.Kind == OpKind.Call) { calls = true; break; }
                any |= calls; if (calls || b.Ops.Count == 0) continue; ulong[] g = new ulong[words], k = new ulong[words];
                for (int i = 0; i < b.Ops.Count; i++) { Op op = b.Ops[i]; if (op.HasOut) Bits.Set(k, op.Out); }
                Step(b, g); gen[b] = g; kill[b] = k;
            }
            foreach (Method m in p.Methods) { needs[m] = new ulong[words]; sure[m] = new ulong[words]; }
            if (any)
            {
                Surely(kill);
                // first each method by itself, as if nobody needed anything after it: what is left at its entry it needs itself
                Solve(order, gen, kill, true); foreach (Method m in p.Methods) Array.Copy(In[m.Entry], needs[m], words); foreach (Block b in order) Array.Clear(In[b], 0, words);
            }
            Solve(order, gen, kill, false);
        }

        // methods that are called before those that call them: what is worked out from the inside to the outside is right the first time, but for recursion
        private readonly List<Method> inward = new List<Method>(); private bool circle;
        private void Inward()
        {
            var state = new Dictionary<Method, int>(); var stack = new Stack<(Method m, IEnumerator<Method> c)>();
            IEnumerable<Method> Called(Method m) { var seen = new HashSet<Method>(); foreach (Block b in m.Blocks) foreach (Op op in b.Ops) if (op.Kind == OpKind.Call && seen.Add(op.Callee)) yield return op.Callee; }
            foreach (Method root in p.Methods)
            {
                if (state.ContainsKey(root)) continue; state[root] = 1; stack.Push((root, Called(root).GetEnumerator()));
                while (stack.Count > 0)
                {
                    var t = stack.Peek(); if (!t.c.MoveNext()) { state[t.m] = 2; inward.Add(t.m); stack.Pop(); continue; } Method n = t.c.Current;
                    if (!state.TryGetValue(n, out int s)) { state[n] = 1; stack.Push((n, Called(n).GetEnumerator())); } else if (s == 1) circle = true;
                }
            }
        }

        private readonly Dictionary<Method, ulong[]> needs = new Dictionary<Method, ulong[]>(), sure = new Dictionary<Method, ulong[]>();

        private void Solve(List<Block> order, BlockMap gen, BlockMap kill, bool alone)
        {
            bool again = true; var live = new ulong[words];
            while (again)
            {
                again = false;
                foreach (Block b in order)
                {
                    if (alone && b.Term == TermKind.Return) Array.Clear(live, 0, words); else Out(b, live);
                    if (gen.TryGetValue(b, out ulong[] g)) { ulong[] k = kill[b]; for (int w = 0; w < words; w++) live[w] = live[w] & ~k[w] | g[w]; again |= Bits.Or(In[b], live); continue; }
                    for (int i = b.Ops.Count - 1; i >= 0; i--)
                    {
                        Op op = b.Ops[i];
                        if (op.Kind != OpKind.Call) { Step(op, live); continue; }
                        if (alone) { ulong[] n = In[op.Callee.Entry], s = sure[op.Callee]; for (int w = 0; w < words; w++) live[w] = live[w] & ~s[w] | n[w]; }
                        else { again |= Bits.Or(ret[op.Callee], live); Step(op, live); }
                    }
                    again |= Bits.Or(In[b], live);
                }
            }
        }

        // what a method has written on every way from its entry back to its caller
        private void Surely(BlockMap kill)
        {
            foreach (Method m in p.Methods) for (int w = 0; w < words; w++) sure[m][w] = ~0ul; bool again = true; int guard = 0;
            while (again)
            {
                again = false; if (++guard > 60) { foreach (Method m in p.Methods) Array.Clear(sure[m], 0, words); return; }
                foreach (Method m in inward)
                {
                    if (m.Calls == 0 && m.Exported && !circle) { Array.Clear(sure[m], 0, words); continue; } // nobody asks
                    List<Block> order = Flow.ReversePostorder(m); var at = new BlockMap(p); foreach (Block b in order) { var a = new ulong[words]; if (b != m.Entry) for (int w = 0; w < words; w++) a[w] = ~0ul; at[b] = a; }
                    var end = new ulong[words]; for (int w = 0; w < words; w++) end[w] = ~0ul; bool more = true; var now = new ulong[words];
                    while (more)
                    {
                        more = false;
                        foreach (Block b in order)
                        {
                            Array.Copy(at[b], now, words);
                            if (kill.TryGetValue(b, out ulong[] k)) Bits.Or(now, k); else foreach (Op op in b.Ops) { if (op.Kind == OpKind.Call) Bits.Or(now, sure[op.Callee]); else if (op.HasOut) Bits.Set(now, op.Out); }
                            if (b.Term == TermKind.Return) { for (int w = 0; w < words; w++) end[w] &= now[w]; continue; }
                            foreach (Block s in b.Succ()) { if (s == m.Entry) continue; ulong[] t = at[s]; for (int w = 0; w < words; w++) { ulong v = t[w] & now[w]; if (v != t[w]) { t[w] = v; more = true; } } }
                        }
                    }
                    for (int w = 0; w < words; w++) if (sure[m][w] != end[w]) { sure[m][w] = end[w]; again |= circle; }
                }
            }
        }

        // what the block needs from before it, whatever comes after
        private void Step(Block b, ulong[] live) { for (int i = b.Ops.Count - 1; i >= 0; i--) Step(b.Ops[i], live); }

        public void Out(Block b, ulong[] live)
        {
            Array.Clear(live, 0, words);
            if (b.Term == TermKind.Return) Array.Copy(ret[b.Method], live, words);
            else if (b.Term == TermKind.Exit) { Bits.Or(live, SeenAtBarrier); if (b.Method.Result >= 0) Bits.Set(live, b.Method.Result); }
            else foreach (Block s in b.Succ()) Bits.Or(live, In[s]);
            if (b.Term == TermKind.Branch || b.Term == TermKind.Switch) Bits.Set(live, b.Cond);
        }

        /// <summary>From after an operation to before it.</summary>
        public void Step(Op op, ulong[] live)
        {
            if (op.Kind == OpKind.Call)
            {
                // what the method needs itself, and what is needed after this call and not certainly written by it. What other callers need is not our business
                ulong[] n = needs[op.Callee], s = sure[op.Callee]; for (int w = 0; w < words; w++) live[w] = live[w] & ~s[w] | n[w]; return;
            }
            if (op.HasOut) Bits.Clear(live, op.Out);
            if (op.Kind == OpKind.Extern && !op.X.NoThrow) Bits.Or(live, op.X.Fx == Fx.Barrier ? SeenAtBarrier : Seen);
            for (int k = 0; k < op.InCount; k++) Bits.Set(live, op.A[k]);
        }
    }
}
