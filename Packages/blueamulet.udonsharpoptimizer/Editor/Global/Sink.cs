using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// "float a = ..., b = ...; if (done) return; use(a, b);": what only one side of a branch needs is worked out on that side.
    /// Only for work that cannot fail and has no effect, never into a loop, never over anything that could change what it reads.
    /// </summary>
    internal static class Sink
    {
        public static int Run(Program p)
        {
            int n = 0; Flow.Summaries(p);
            foreach (Method m in p.Methods) Passes.Loops(m);
            var live = new Liveness(p); int limit = live.Seen.Length << 6;
            foreach (Method m in p.Methods)
                foreach (Block b in new List<Block>(m.Blocks))
                {
                    if (b.Term != TermKind.Branch || b.Next == b.Else) continue;
                    for (int i = b.Ops.Count - 1; i >= 0; i--)
                    {
                        Op op = b.Ops[i];
                        if (op.Kind == OpKind.Extern ? op.X.Fx != Fx.Pure || !op.HasOut || op.Writes != 0 : op.Kind != OpKind.Copy) continue;
                        int o = op.Out; if (!p.Slots[o].Free || o >= limit || b.Cond == o) continue; bool known = true; for (int k = 0; k < op.InCount; k++) if (op.A[k] >= limit) known = false; if (!known) continue;
                        bool yes = Needed(live, b.Next, o), no = Needed(live, b.Else, o); if (yes == no) continue;
                        Block to = yes ? b.Next : b.Else; if (to.Loop > b.Loop || to == b || !Alone(p, b, i, op, o)) continue;
                        if (to.Preds != 1 || to == m.Entry || to.Tags.Count > 0 || to.PushExit)
                        {
                            Block via = p.NewBlock(m); via.Index = b.Index; via.Term = TermKind.Goto; via.Next = to; via.Origin = b.Origin; via.Loop = b.Loop; via.Preds = 1; live.In[via] = (ulong[])live.In[to].Clone();
                            if (yes) b.Next = via; else b.Else = via; to = via;
                        }
                        b.Ops.RemoveAt(i); to.Ops.Insert(0, op); n++; p.Note(Kind.OneSide, op.Origin, 0);
                        // from here on the arguments are needed there, and the result is not any more
                        ulong[] into = live.In[to]; Bits.Clear(into, o); for (int k = 0; k < op.InCount; k++) Bits.Set(into, op.A[k]);
                    }
                }
            if (n > 0) { Flow.Clean(p); Flow.Summaries(p); }
            return n;
        }

        private static bool Needed(Liveness live, Block b, int s) => !live.In.TryGetValue(b, out ulong[] l) || Bits.Has(l, s);

        // nothing after it in the block reads its result, writes it or its arguments, or could run another program
        private static bool Alone(Program p, Block b, int at, Op op, int o)
        {
            for (int i = at + 1; i < b.Ops.Count; i++)
            {
                Op q = b.Ops[i]; if (q.Kind == OpKind.Call || q.Kind == OpKind.Extern && (q.X.Fx == Fx.Barrier || q.X.Clock)) return false;
                for (int k = 0; k < q.A.Length; k++)
                {
                    if (q.A[k] == o) return false;
                    bool writes = q.HasOut && k == q.A.Length - 1 || q.Kind == OpKind.Extern && ((q.Writes >> k & 1) != 0 || k == 0 && q.X.Instance && p.Slots[q.A[0]].System != null && p.Slots[q.A[0]].System.IsValueType);
                    if (writes) for (int j = 0; j < op.InCount; j++) if (op.A[j] == q.A[k]) return false;
                }
            }
            return true;
        }
    }
}
