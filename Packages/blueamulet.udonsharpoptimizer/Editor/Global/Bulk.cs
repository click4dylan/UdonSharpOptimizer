using System;
using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// "for (int i = 0; i < n; i++) b[i] = a[i];" and "... b[i] = 0;", also for several arrays at once: Array.Copy and Array.Clear.
    /// The first turn runs as it is written: a missing array or a wrong first index stops the program where it always did. After it every array is known to be there;
    /// if one is too short for the rest, the written loop goes on and fails at the same element as before. No other program can run in between, so nobody sees the difference.
    /// </summary>
    internal static class Bulk
    {
        // element types whose arrays hold nothing but that type: no array of a derived type can hide behind them
        private static readonly HashSet<string> Plain = new HashSet<string> { "SystemSingleArray", "SystemInt32Array", "SystemBooleanArray", "SystemDoubleArray", "SystemByteArray", "SystemSByteArray", "SystemInt16Array", "SystemUInt16Array", "SystemUInt32Array", "SystemInt64Array", "SystemUInt64Array", "SystemCharArray", "SystemStringArray", "UnityEngineVector2Array", "UnityEngineVector3Array", "UnityEngineVector4Array", "UnityEngineQuaternionArray", "UnityEngineColorArray", "UnityEngineColor32Array", "UnityEngineMatrix4x4Array" };
        private const string Less = "SystemInt32.__op_LessThan__SystemInt32_SystemInt32__SystemBoolean", Greater = "SystemInt32.__op_GreaterThan__SystemInt32_SystemInt32__SystemBoolean", AtMost = "SystemInt32.__op_LessThanOrEqual__SystemInt32_SystemInt32__SystemBoolean", Add = "SystemInt32.__op_Addition__SystemInt32_SystemInt32__SystemInt32", Sub = "SystemInt32.__op_Subtraction__SystemInt32_SystemInt32__SystemInt32";
        private const string Copy = "SystemArray.__Copy__SystemArray_SystemInt32_SystemArray_SystemInt32_SystemInt32__SystemVoid", Clear = "SystemArray.__Clear__SystemArray_SystemInt32_SystemInt32__SystemVoid";

        public static int Run(Program p)
        {
            int n = 0; var live = new Liveness(p);
            foreach (Method m in p.Methods) foreach (Block h in new List<Block>(m.Blocks)) if (One(p, m, h, live)) n++;
            if (n > 0) Flow.Clean(p);
            return n;
        }

        private static bool One(Program p, Method m, Block h, Liveness live)
        {
            if (h.Term != TermKind.Branch || h.Ops.Count == 0 || h.Ops.Count > 2 || h.Tags.Count > 0 || h.PushExit || h == m.Entry || !live.In.ContainsKey(h)) return false;
            Op test = h.Ops[h.Ops.Count - 1]; if (test.Kind != OpKind.Extern || test.Out != h.Cond || !p.Slots[h.Cond].Free) return false;
            int i, n; if (test.X.Signature == Less) { i = test.A[0]; n = test.A[1]; } else if (test.X.Signature == Greater) { i = test.A[1]; n = test.A[0]; } else return false;
            Block b = h.Next, x = h.Else; if (b == h || x == h || x == b || b.Term != TermKind.Goto || b.Next != h || b.Tags.Count > 0 || b.PushExit || b == m.Entry || b.Ops.Count < 2 || !live.In.ContainsKey(x)) return false;
            if (!p.Slots[i].Free || i == n || h.Cond == i || h.Cond == n) return false;
            int measured = -1; if (h.Ops.Count == 2) { Op len = h.Ops[0]; if (!Length(len) || len.Out != n || !p.Slots[n].Free) return false; measured = len.A[0]; }
            // the turn: pairs of read and write, or writes of zero, then i + 1
            Op step = b.Ops[b.Ops.Count - 1]; if (step.Kind != OpKind.Extern || step.X.Signature != Add || step.Out != i || !(step.A[0] == i && One(p, step.A[1]) || step.A[1] == i && One(p, step.A[0]))) return false;
            var parts = new List<(int from, int to, Op at)>(); var arrays = new List<int>(); var temps = new HashSet<int>(); int k = 0;
            for (; k < b.Ops.Count - 1; k++)
            {
                Op op = b.Ops[k]; if (op.Kind != OpKind.Extern || !Plain.Contains(op.X.Module) || p.Slots[op.A[0]].Type != op.X.Module) return false;
                if (op.X.Name == "Get" && op.A.Length == 3 && op.A[1] == i)
                {
                    int t = op.A[2]; if (k + 1 >= b.Ops.Count - 1) return false; Op put = b.Ops[++k];
                    if (put.Kind != OpKind.Extern || put.X.Module != op.X.Module || put.X.Name != "Set" || put.A.Length != 3 || put.A[1] != i || put.A[2] != t || p.Slots[put.A[0]].Type != op.X.Module || !p.Slots[t].Free || t == i || t == n) return false;
                    if (Bits.Has(live.In[h], t) || Bits.Has(live.In[x], t)) return false; temps.Add(t); parts.Add((op.A[0], put.A[0], put)); if (!arrays.Contains(op.A[0])) arrays.Add(op.A[0]); if (!arrays.Contains(put.A[0])) arrays.Add(put.A[0]);
                }
                else if (op.X.Name == "Set" && op.A.Length == 3 && op.A[1] == i && p.Slots[op.A[2]].Const && Zero(p.Slots[op.A[2]])) { parts.Add((-1, op.A[0], op)); if (!arrays.Contains(op.A[0])) arrays.Add(op.A[0]); }
                else return false;
            }
            if (parts.Count == 0 || arrays.Count > 6 || temps.Contains(h.Cond) || p.Slots[n].Const && p.Slots[n].Default is int few && few < 4) return false;
            foreach (int a in arrays) if (temps.Contains(a) || a == i || a == h.Cond || a == n) return false;
            if (measured >= 0 && (temps.Contains(measured) || measured == i || measured == h.Cond)) return false;
            if (Bits.Has(live.In[x], h.Cond)) return false;

            // the first turn and what follows it; whoever came to the loop from outside comes here now
            Block Make(int loop) { Block q = p.NewBlock(m); q.Index = h.Index; q.Origin = h.Origin; q.Loop = loop; return q; }
            int outer = Math.Max(0, h.Loop - 1); Block first = Make(outer), turn = Make(outer), rest = Make(outer); uint o = b.Ops[0].Origin;
            foreach (Block q in m.Blocks) if (q != b && q != first && q != turn && q != rest) q.Retarget(h, first);
            foreach (Op op in h.Ops) first.Ops.Add(op.Clone()); first.Term = TermKind.Branch; first.Cond = h.Cond; first.Next = turn; first.Else = x;
            foreach (Op op in b.Ops) turn.Ops.Add(op.Clone()); Block at = turn;
            foreach (int a in arrays)
            {
                if (a == measured) continue; int l = p.NewSlot(IntLike(p), "opt"), c = p.NewSlot(h.Cond, "opt");
                at.Ops.Add(p.MakeExtern(ExternInfo.Get(p.Slots[a].Type + ".__get_Length__SystemInt32"), new[] { a, l }, o)); at.Ops.Add(p.MakeExtern(ExternInfo.Get(AtMost), new[] { n, l, c }, o));
                Block good = Make(outer); at.Term = TermKind.Branch; at.Cond = c; at.Next = good; at.Else = h; at.Origin = o; at = good;
            }
            at.Term = TermKind.Goto; at.Next = rest; at.Origin = o; int count = p.NewSlot(IntLike(p), "opt"); rest.Ops.Add(p.MakeExtern(ExternInfo.Get(Sub), new[] { n, i, count }, o));
            foreach (var w in parts) rest.Ops.Add(w.from < 0 ? p.MakeExtern(ExternInfo.Get(Clear), new[] { w.to, i, count }, w.at.Origin) : p.MakeExtern(ExternInfo.Get(Copy), new[] { w.from, i, w.to, i, count }, w.at.Origin));
            if (Bits.Has(live.In[x], i)) rest.Ops.Add(Op.Copy(n, i, o));
            rest.Term = TermKind.Goto; rest.Next = x; rest.Origin = o; return true;
        }

        private static bool Length(Op op) => op.Kind == OpKind.Extern && op.X.Name == "get_Length" && op.A.Length == 2 && op.X.Module.EndsWith("Array", StringComparison.Ordinal);
        private static bool One(Program p, int s) => p.Slots[s].Const && p.Slots[s].Default is int v && v == 1;
        private static int IntLike(Program p) => p.Constant(p.Context.ModuleEmitContext.GetTypeSymbol(Microsoft.CodeAnalysis.SpecialType.System_Int32), 1);

        private static bool Zero(Slot s)
        {
            switch (s.Default)
            {
                case null: return s.Type == "SystemString" || s.Type == "SystemObject";
                case float f: return BitConverter.ToInt32(BitConverter.GetBytes(f), 0) == 0; // not -0
                case double d: return BitConverter.DoubleToInt64Bits(d) == 0;
                case int v: return v == 0; case uint v: return v == 0; case bool v: return !v; case byte v: return v == 0; case sbyte v: return v == 0; case short v: return v == 0; case ushort v: return v == 0; case long v: return v == 0; case ulong v: return v == 0; case char v: return v == 0;
                default: return false;
            }
        }
    }
}
