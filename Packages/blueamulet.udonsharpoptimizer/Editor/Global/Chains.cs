using System;
using System.Collections.Generic;
using UdonSharp.Compiler.Emit;
using UdonSharp.Compiler.Symbols;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// "if (s == 0) ... else if (s == 1) ... else if (s == 2) ...", and a switch that UdonSharp makes into such a chain: every test costs an extern and a branch.
    /// Close numbers go through a table of addresses, scattered ones through a table over some of their bits with one test at the end;
    /// the way is as long for the last case as for the first. Whole numbers only: nothing here can fail or round.
    /// </summary>
    internal static class Chains
    {
        private const string Equal = "SystemInt32.__op_Equality__SystemInt32_SystemInt32__SystemBoolean", Unequal = "SystemInt32.__op_Inequality__SystemInt32_SystemInt32__SystemBoolean";
        private sealed class Test { public Block B, Hit, Miss; public int X, K, Constant; }

        public static int Run(Program p, int least)
        {
            var live = new Liveness(p); var tests = new Dictionary<Block, Test>(); int done = 0;
            foreach (Method m in p.Methods) foreach (Block b in m.Blocks) { Test t = Read(p, b, live); if (t != null) tests[b] = t; }
            var inside = new HashSet<Block>();
            foreach (Test t in tests.Values) if (Follows(tests, t, out Test n)) inside.Add(n.B);
            foreach (Test head in new List<Test>(tests.Values))
            {
                if (inside.Contains(head.B)) continue;
                var cases = new List<(int k, int slot, Block to)>(); var seen = new HashSet<int>(); var been = new HashSet<Block>(); Test t = head, n = null;
                while (true) { been.Add(t.B); if (seen.Add(t.K)) cases.Add((t.K, t.Constant, t.Hit)); if (!Follows(tests, t, out n) || been.Contains(n.B)) break; t = n; }
                if (cases.Count < least) continue;
                if (Close(p, head, cases, t.Miss) || Scattered(p, head, cases, t.Miss)) done++;
            }
            if (done > 0) Flow.Clean(p);
            return done;
        }

        private static bool Follows(Dictionary<Block, Test> tests, Test t, out Test next) => tests.TryGetValue(t.Miss, out next) && next.X == t.X && next.B.Ops.Count == 1 && next.B.Tags.Count == 0 && !next.B.PushExit && next.B != t.B;

        private static Test Read(Program p, Block b, Liveness live)
        {
            if (b.Term != TermKind.Branch || b.Ops.Count == 0 || b.Next == b.Else) return null; Op op = b.Ops[b.Ops.Count - 1];
            if (op.Kind != OpKind.Extern || op.X.Signature != Equal && op.X.Signature != Unequal || op.Out != b.Cond || !p.Slots[b.Cond].Free) return null;
            int x = op.A[0], c = op.A[1]; if (p.Slots[x].Const) { x = op.A[1]; c = op.A[0]; }
            if (p.Slots[x].Const || !(p.Slots[c].Const && p.Slots[c].Default is int k) || x == b.Cond || p.Slots[x].Type != "SystemInt32") return null;
            foreach (Block s in b.Succ()) if (Bits.Has(live.In[s], b.Cond)) return null;
            bool eq = op.X.Signature == Equal; return new Test { B = b, X = x, K = k, Constant = c, Hit = eq ? b.Next : b.Else, Miss = eq ? b.Else : b.Next };
        }

        // k - low + 1, held between 0 and one past the last: both ends lead to where no case fits. Numbers that run over come out beyond the ends as well
        private static bool Close(Program p, Test head, List<(int k, int slot, Block to)> cases, Block miss)
        {
            long low = long.MaxValue, high = long.MinValue; foreach (var c in cases) { low = Math.Min(low, c.k); high = Math.Max(high, c.k); }
            bool shift = low < 1 || low > 32; long from = shift ? low - 1 : 0, size = high - from + 2; if (high - low + 1 > cases.Count * 4L || size > 1024 || from < int.MinValue || high >= int.MaxValue) return false;
            var table = new Block[size]; for (int i = 0; i < size; i++) table[i] = miss; foreach (var c in cases) table[c.k - from] = c.to;
            Block b = head.B; Op last = b.Ops[b.Ops.Count - 1]; uint o = last.Origin; b.Ops.RemoveAt(b.Ops.Count - 1); int at = p.NewSlot(cases[0].slot, "opt"), x = head.X;
            if (shift) { b.Ops.Add(p.MakeExtern(ExternInfo.Get("SystemInt32.__op_Subtraction__SystemInt32_SystemInt32__SystemInt32"), new[] { x, Int(p, (int)from), at }, o)); x = at; }
            b.Ops.Add(p.MakeExtern(ExternInfo.Get("UnityEngineMathf.__Clamp__SystemInt32_SystemInt32_SystemInt32__SystemInt32"), new[] { x, Int(p, 0), Int(p, (int)size - 1), at }, o));
            Jump(p, b, at, table, o); return true;
        }

        // the lowest bits that tell all the cases apart are the place in the table; each case then makes sure that it is really meant
        private static bool Scattered(Program p, Test head, List<(int k, int slot, Block to)> cases, Block miss)
        {
            for (int size = 8; size <= 1024 && size <= cases.Count * 16; size *= 2)
            {
                var place = new int[size]; bool apart = true; for (int i = 0; i < size; i++) place[i] = -1;
                for (int i = 0; i < cases.Count && apart; i++) { int j = cases[i].k & size - 1; if (place[j] >= 0) apart = false; place[j] = i; }
                if (!apart) continue;
                Block b = head.B; Op last = b.Ops[b.Ops.Count - 1]; uint o = last.Origin; b.Ops.RemoveAt(b.Ops.Count - 1); int at = p.NewSlot(cases[0].slot, "opt"); var table = new Block[size];
                for (int i = 0; i < size; i++)
                {
                    if (place[i] < 0) { table[i] = miss; continue; } var c = cases[place[i]]; Block t = p.NewBlock(b.Method); t.Index = b.Index; t.Origin = o; t.Loop = b.Loop;
                    t.Ops.Add(p.MakeExtern(ExternInfo.Get(Equal), new[] { head.X, c.slot, b.Cond }, o)); t.Term = TermKind.Branch; t.Cond = b.Cond; t.Next = c.to; t.Else = miss; table[i] = t;
                }
                b.Ops.Add(p.MakeExtern(ExternInfo.Get("SystemInt32.__op_LogicalAnd__SystemInt32_SystemInt32__SystemInt32"), new[] { head.X, Int(p, size - 1), at }, o));
                Jump(p, b, at, table, o); return true;
            }
            return false;
        }

        private static int Int(Program p, int v) => p.Constant(p.Context.ModuleEmitContext.GetTypeSymbol(Microsoft.CodeAnalysis.SpecialType.System_Int32), v);

        private static void Jump(Program p, Block b, int index, Block[] table, uint origin)
        {
            EmitContext e = p.Context.ModuleEmitContext; TypeSymbol number = e.GetTypeSymbol(Microsoft.CodeAnalysis.SpecialType.System_UInt32); string name; int n = p.Slots.Count; do name = "__gintnl_SwitchTable_opt_" + n++; while (p.ByName.ContainsKey(name));
            var v = new Value(p.Context.AssemblyModule.RootTable, name, number.MakeArrayType(e), Value.ValueFlags.InternalGlobal) { DefaultValue = new uint[table.Length] }; p.Context.AssemblyModule.RootTable.Values.Add(v);
            string an; do an = "__opt_SystemUInt32_" + n++; while (p.ByName.ContainsKey(an)); var a = new Value(p.Context.AssemblyModule.RootTable, an, number, Value.ValueFlags.Internal); p.Context.AssemblyModule.RootTable.Values.Add(a);
            int address = p.SlotOf(a); b.Ops.Add(p.MakeExtern(ExternInfo.Get("SystemUInt32Array.__Get__SystemInt32__SystemUInt32"), new[] { p.SlotOf(v), index, address }, origin));
            b.Term = TermKind.Switch; b.Cond = address; b.Table = table; b.TableValue = v; b.Next = b.Else = null; b.Origin = origin;
        }
    }
}
