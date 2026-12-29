using System;
using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// Between which numbers a whole number must lie at each place: a counter that starts at 0 and goes up is never negative, k & 7 is at most 7.
    /// Tests whose outcome follows from that are not made ("if (x < 0 || x >= Width) return" in a helper that a loop calls). Only variables no other program can reach.
    /// </summary>
    internal static class Ranges
    {
        private struct R { public long Lo, Hi; public R(long lo, long hi) { Lo = lo; Hi = hi; } public bool Same(R o) => Lo == o.Lo && Hi == o.Hi; }
        private const long Min = int.MinValue, Max = int.MaxValue;
        private static readonly R All = new R(Min, Max);

        public static int Run(Program p)
        {
            int n = 0; Flow.Summaries(p);
            foreach (Method m in p.Methods)
            {
                bool any = false; foreach (Block b in m.Blocks) foreach (Op op in b.Ops) if (Compares(op)) any = true; if (!any || m.Blocks.Count > 1500) continue;
                List<Block> order = Flow.ReversePostorder(m); var at = new Dictionary<Block, Dictionary<int, R>>(); var visits = new Dictionary<Block, int>(); var todo = new SortedSet<int>(); var num = new Dictionary<Block, int>(); for (int i = 0; i < order.Count; i++) num[order[i]] = i;
                var roots = new HashSet<Block>(m.Exports) { m.Entry }; foreach (Block r in roots) if (num.ContainsKey(r)) { at[r] = new Dictionary<int, R>(); todo.Add(num[r]); }
                int steps = 0;
                while (todo.Count > 0)
                {
                    if (++steps > order.Count * 12 + 200) { at = null; break; } int k = todo.Min; todo.Remove(k); Block b = order[k]; var f = new Dictionary<int, R>(at[b]); foreach (Op op in b.Ops) Step(p, op, f);
                    foreach (Block s in b.Succ())
                    {
                        Dictionary<int, R> g = f; if (b.Term == TermKind.Branch && b.Next != b.Else) { g = Edge(p, b, f, s == b.Next); if (g == null) continue; } // nobody goes that way
                        if (!at.TryGetValue(s, out var old)) { at[s] = new Dictionary<int, R>(g); todo.Add(num[s]); continue; } if (roots.Contains(s)) { if (old.Count > 0) { old.Clear(); todo.Add(num[s]); } continue; }
                        visits.TryGetValue(s, out int v); visits[s] = v + 1; bool changed = false; var gone = new List<int>(); var grown = new List<KeyValuePair<int, R>>();
                        foreach (var kv in old)
                        {
                            if (!g.TryGetValue(kv.Key, out R r)) { gone.Add(kv.Key); continue; } R u = new R(Math.Min(kv.Value.Lo, r.Lo), Math.Max(kv.Value.Hi, r.Hi)); if (u.Same(kv.Value)) continue;
                            if (v > 3) { if (u.Lo < kv.Value.Lo) u.Lo = Min; if (u.Hi > kv.Value.Hi) u.Hi = Max; } if (u.Same(All)) gone.Add(kv.Key); else grown.Add(new KeyValuePair<int, R>(kv.Key, u));
                        }
                        foreach (int q in gone) { old.Remove(q); changed = true; } foreach (var kv in grown) { old[kv.Key] = kv.Value; changed = true; } if (changed) todo.Add(num[s]);
                    }
                }
                if (at == null) continue;
                foreach (Block b in order)
                {
                    if (!at.TryGetValue(b, out var f)) continue; f = new Dictionary<int, R>(f);
                    for (int i = 0; i < b.Ops.Count; i++)
                    {
                        Op op = b.Ops[i]; Step(p, op, f); if (!Compares(op) || p.Slots[op.A[0]].Const && p.Slots[op.A[1]].Const) continue; int known = Decide(op.X.Name, Of(p, f, op.A[0]), Of(p, f, op.A[1])); if (known < 0) continue;
                        int c = p.Constant(p.Context.ModuleEmitContext.GetTypeSymbol(Microsoft.CodeAnalysis.SpecialType.System_Boolean), known == 1); if (c < 0) continue; b.Ops[i] = Op.Copy(c, op.Out, op.Origin); n++; p.Note(Kind.KnownTest, op.Origin, Price.Of(p, op));
                    }
                }
            }
            return n;
        }

        private static bool Compares(Op op) => op.Kind == OpKind.Extern && op.X.Module == "SystemInt32" && op.X.N == 3 && op.X.Ret == "SystemBoolean" && op.X.Name.StartsWith("op_", StringComparison.Ordinal);
        private static bool Ours(Program p, int s) => p.Slots[s].Free && p.Slots[s].Type == "SystemInt32";
        private static R Of(Program p, Dictionary<int, R> f, int s) { if (p.Slots[s].Const) return p.Slots[s].Default is int v ? new R(v, v) : All; return f.TryGetValue(s, out R r) ? r : All; }
        private static R Fit(long lo, long hi) => lo < Min || hi > Max || lo > hi ? All : new R(lo, hi);
        private static void Put(Program p, Dictionary<int, R> f, int s, R r) { if (Ours(p, s) && !r.Same(All)) f[s] = r; else f.Remove(s); }

        private static void Step(Program p, Op op, Dictionary<int, R> f)
        {
            if (op.Kind == OpKind.Call) { foreach (int s in Bits.Each(op.Callee.Written)) f.Remove(s); return; }
            if (op.Kind == OpKind.Copy) { Put(p, f, op.A[1], p.Slots[op.A[0]].Type == "SystemInt32" ? Of(p, f, op.A[0]) : All); return; }
            R r = All; string n = op.X.Name;
            if (op.X.HasOut && p.Slots[op.Out].Type == "SystemInt32" && op.X.Ret == "SystemInt32")
            {
                if (op.X.Module == "SystemInt32" && op.X.N == 3)
                {
                    R a = Of(p, f, op.A[0]), b = Of(p, f, op.A[1]);
                    switch (n)
                    {
                        case "op_Addition": r = Fit(a.Lo + b.Lo, a.Hi + b.Hi); break;
                        case "op_Subtraction": r = Fit(a.Lo - b.Hi, a.Hi - b.Lo); break;
                        case "op_Multiplication": if (a.Lo >= 0 && b.Lo >= 0) r = Fit(a.Lo * b.Lo, a.Hi * b.Hi); break;
                        case "op_LogicalAnd": if (a.Lo >= 0 || b.Lo >= 0) r = new R(0, a.Lo >= 0 && b.Lo >= 0 ? Math.Min(a.Hi, b.Hi) : a.Lo >= 0 ? a.Hi : b.Hi); break;
                        case "op_Remainder": case "op_Modulus": if (b.Lo == b.Hi && b.Lo > 0) r = a.Lo >= 0 ? new R(0, Math.Min(a.Hi, b.Lo - 1)) : new R(-(b.Lo - 1), b.Lo - 1); break;
                        case "op_Division": if (b.Lo == b.Hi && b.Lo > 0) r = Fit(a.Lo / b.Lo, a.Hi / b.Lo); break;
                        case "op_RightShift": if (a.Lo >= 0 && b.Lo == b.Hi && b.Lo >= 0 && b.Lo < 32) r = new R(a.Lo >> (int)b.Lo, a.Hi >> (int)b.Lo); break;
                    }
                }
                else if (op.X.Module == "UnityEngineMathf" && n == "Clamp" && op.X.N == 4) { R lo = Of(p, f, op.A[1]), hi = Of(p, f, op.A[2]); if (lo.Hi <= hi.Lo) r = new R(lo.Lo, hi.Hi); }
                else if (n == "get_Length" && op.X.Module.EndsWith("Array", StringComparison.Ordinal)) r = new R(0, Max);
                else if (op.X.Module == "SystemConvert" && op.X.N == 2) { string t = op.X.Params[0]; if (t == "SystemByte") r = new R(0, 255); else if (t == "SystemChar" || t == "SystemUInt16") r = new R(0, 65535); else if (t == "SystemInt16") r = new R(-32768, 32767); else if (t == "SystemBoolean") r = new R(0, 1); }
            }
            for (int k = 0; k < op.A.Length; k++) if ((op.Writes >> k & 1) != 0) f.Remove(op.A[k]);
            if (op.X.HasOut) Put(p, f, op.Out, r);
        }

        private static int Decide(string name, R a, R b)
        {
            switch (name)
            {
                case "op_LessThan": return a.Hi < b.Lo ? 1 : a.Lo >= b.Hi ? 0 : -1;
                case "op_LessThanOrEqual": return a.Hi <= b.Lo ? 1 : a.Lo > b.Hi ? 0 : -1;
                case "op_GreaterThan": return a.Lo > b.Hi ? 1 : a.Hi <= b.Lo ? 0 : -1;
                case "op_GreaterThanOrEqual": return a.Lo >= b.Hi ? 1 : a.Hi < b.Lo ? 0 : -1;
                case "op_Equality": return a.Lo == a.Hi && a.Same(b) ? 1 : a.Hi < b.Lo || a.Lo > b.Hi ? 0 : -1;
                case "op_Inequality": return a.Lo == a.Hi && a.Same(b) ? 0 : a.Hi < b.Lo || a.Lo > b.Hi ? 1 : -1;
                default: return -1;
            }
        }

        // what is known on one side of a branch; null if that side is never taken
        private static Dictionary<int, R> Edge(Program p, Block b, Dictionary<int, R> f, bool yes)
        {
            Op test = null; int at = -1; for (int i = b.Ops.Count - 1; i >= 0; i--) { Op q = b.Ops[i]; if (q.Kind == OpKind.Call) return f; bool writes = q.HasOut && q.Out == b.Cond; if (q.Kind == OpKind.Extern) for (int k = 0; k < q.A.Length; k++) if ((q.Writes >> k & 1) != 0 && q.A[k] == b.Cond) return f; if (writes) { test = q; at = i; break; } }
            if (test == null || !Compares(test) || test.Out == test.A[0] || test.Out == test.A[1]) return f; int x = test.A[0], y = test.A[1];
            for (int i = at + 1; i < b.Ops.Count; i++) { Op q = b.Ops[i]; if (q.Kind == OpKind.Call || q.HasOut && (q.Out == x || q.Out == y)) return f; if (q.Kind == OpKind.Extern && q.Writes != 0) return f; }
            R a = Of(p, f, x), c = Of(p, f, y); string n = test.X.Name;
            if (!yes) n = n == "op_LessThan" ? "op_GreaterThanOrEqual" : n == "op_LessThanOrEqual" ? "op_GreaterThan" : n == "op_GreaterThan" ? "op_LessThanOrEqual" : n == "op_GreaterThanOrEqual" ? "op_LessThan" : n == "op_Equality" ? "op_Inequality" : n == "op_Inequality" ? "op_Equality" : "";
            if (x == y) return f;
            switch (n)
            {
                case "op_LessThan": a.Hi = Math.Min(a.Hi, c.Hi - 1); c.Lo = Math.Max(c.Lo, a.Lo + 1); break;
                case "op_LessThanOrEqual": a.Hi = Math.Min(a.Hi, c.Hi); c.Lo = Math.Max(c.Lo, a.Lo); break;
                case "op_GreaterThan": a.Lo = Math.Max(a.Lo, c.Lo + 1); c.Hi = Math.Min(c.Hi, a.Hi - 1); break;
                case "op_GreaterThanOrEqual": a.Lo = Math.Max(a.Lo, c.Lo); c.Hi = Math.Min(c.Hi, a.Hi); break;
                case "op_Equality": a.Lo = c.Lo = Math.Max(a.Lo, c.Lo); a.Hi = c.Hi = Math.Min(a.Hi, c.Hi); break;
                case "op_Inequality": if (c.Lo == c.Hi) { if (a.Lo == c.Lo) a.Lo++; else if (a.Hi == c.Lo) a.Hi--; } else if (a.Lo == a.Hi) { if (c.Lo == a.Lo) c.Lo++; else if (c.Hi == a.Lo) c.Hi--; } break;
                default: return f;
            }
            if (a.Lo > a.Hi || c.Lo > c.Hi) return null;
            var g = new Dictionary<int, R>(f); if (!p.Slots[x].Const) Put(p, g, x, a); if (!p.Slots[y].Const) Put(p, g, y, c); return g;
        }
    }
}
