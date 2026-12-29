using System;
using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// "float dx = a.x - b.x, dz = a.z - b.z;": six calls. One subtraction of the vectors and two reads give the same numbers in three.
    /// Exact on every platform: each part goes through the same single operation, rounded by itself; nothing is summed inside the engine.
    /// Only where the reads of a and b are needed for nothing else.
    /// </summary>
    internal static class Parts
    {
        private struct Part { public int Vector, K; }
        private sealed class Group { public string Name; public int A, B; public bool ScalarA, ScalarB; public string Module; public readonly List<(int at, int k)> Members = new List<(int, int)>(); }

        public static int Run(Program p)
        {
            var uses = new int[p.Slots.Count]; var defs = new int[p.Slots.Count]; int all = 0;
            foreach (Block b in p.AllBlocks())
            {
                if (b.Term == TermKind.Branch || b.Term == TermKind.Switch) uses[b.Cond]++;
                foreach (Op op in b.Ops) { if (op.Kind == OpKind.Call) continue; for (int k = 0; k < op.A.Length; k++) if (op.HasOut && k == op.A.Length - 1) defs[op.A[k]]++; else { uses[op.A[k]]++; if (op.Kind == OpKind.Extern && (op.Writes >> k & 1) != 0) defs[op.A[k]]++; } }
            }
            foreach (Block b in p.AllBlocks()) for (int again = 0; again < 6 && Flat(p, b, uses, defs); again++) all++;
            foreach (Block b in p.AllBlocks()) for (int again = 0; again < 6; again++) { int n = One(p, b, uses, defs); all += n; if (n == 0) break; }
            return all;
        }

        private static int One(Program p, Block b, int[] uses, int[] defs)
        {
            var part = new Dictionary<int, Part>(); var open = new List<Group>(); var done = new List<Group>();
            void Wrote(int s) { part.Remove(s); List<int> gone = null; foreach (var kv in part) if (kv.Value.Vector == s) (gone ?? (gone = new List<int>())).Add(kv.Key); if (gone != null) foreach (int g in gone) part.Remove(g); for (int i = open.Count - 1; i >= 0; i--) if (open[i].A == s || open[i].B == s) { done.Add(open[i]); open.RemoveAt(i); } }
            for (int i = 0; i < b.Ops.Count; i++)
            {
                Op op = b.Ops[i];
                if (op.Kind == OpKind.Call || op.Kind == OpKind.Extern && (op.X.Fx == Fx.Barrier || op.X.Clock)) { part.Clear(); done.AddRange(open); open.Clear(); continue; }
                if (op.Kind == OpKind.Extern && op.X.Fx == Fx.Pure && op.X.N == 3 && op.X.Module == "SystemSingle" && op.X.Ret == "SystemSingle" && op.A[2] != op.A[0] && op.A[2] != op.A[1])
                {
                    string n = op.X.Name; bool sum = n == "op_Addition" || n == "op_Subtraction", mul = n == "op_Multiplication", div = n == "op_Division";
                    bool a = part.TryGetValue(op.A[0], out Part x), c = part.TryGetValue(op.A[1], out Part y); Group g = null;
                    if ((sum || mul) && a && c && x.K == y.K && p.Slots[x.Vector].Type == p.Slots[y.Vector].Type) g = Join(open, n, x.Vector, y.Vector, false, false, p.Slots[x.Vector].Type);
                    else if ((mul || div) && a && !c && p.Slots[op.A[1]].Type == "SystemSingle") g = Join(open, n, x.Vector, op.A[1], false, true, p.Slots[x.Vector].Type);
                    else if (mul && c && !a && p.Slots[op.A[0]].Type == "SystemSingle") g = Join(open, n, op.A[0], y.Vector, true, false, p.Slots[y.Vector].Type);
                    if (g != null) g.Members.Add((i, a ? x.K : y.K));
                }
                for (int k = 0; k < op.A.Length; k++) if (op.HasOut && k == op.A.Length - 1 || op.Kind == OpKind.Extern && (op.Writes >> k & 1) != 0) Wrote(op.A[k]);
                if (op.Kind == OpKind.Extern && op.X.N == 2 && op.X.Fx == Fx.Pure && op.X.Name.Length == 5 && op.X.Name.StartsWith("get_", StringComparison.Ordinal) && Vector(op.X.Module) && p.Slots[op.A[0]].Type == op.X.Module && "xyzw".IndexOf(op.X.Name[4]) >= 0 && op.A[0] != op.A[1])
                    part[op.A[1]] = new Part { Vector = op.A[0], K = "xyzw".IndexOf(op.X.Name[4]) };
            }
            done.AddRange(open);
            foreach (Group g in done)
            {
                if (g.Members.Count < 2) continue; int saved = 0; var seen = new HashSet<int>(); int first = g.Members[0].at;
                foreach (var m in g.Members) { Op op = b.Ops[m.at]; for (int k = 0; k < 2; k++) { int s = op.A[k]; if (k == 0 ? g.ScalarA : g.ScalarB) continue; if (!seen.Add(s)) continue; int here = (op.A[0] == s ? 1 : 0) + (op.A[1] == s ? 1 : 0); if (s < uses.Length && p.Slots[s].Free && defs[s] == 1 && uses[s] == here) saved++; } }
                if (saved < 2) continue; // a read costs what an operation costs: two of them have to go
                string name = g.Name == "op_Multiplication" ? (g.ScalarA || g.ScalarB ? "op_Multiply" : "Scale") : g.Name, sig = g.Module + ".__" + name + "__" + (g.ScalarA ? "SystemSingle" : g.Module) + "_" + (g.ScalarB ? "SystemSingle" : g.Module) + "__" + g.Module;
                ExternInfo whole; try { whole = ExternInfo.Get(sig); } catch (Exception) { continue; }
                int like = g.ScalarA ? g.B : g.A, t = p.NewSlot(like, "opt"); uint at = b.Ops[first].Origin;
                foreach (var m in g.Members) { Op op = b.Ops[m.at]; b.Ops[m.at] = p.MakeExtern(ExternInfo.Get(g.Module + ".__get_" + "xyzw"[m.k] + "__SystemSingle"), new[] { t, op.A[2] }, op.Origin); }
                b.Ops.Insert(first, p.MakeExtern(whole, new[] { g.A, g.B, t }, at));
                return 1; // the places have moved: look at the block anew
            }
            return 0;
        }

        // "new Vector3(d.x, 0f, d.z)": two reads and a constructor. If d is not needed any more, one part of it is written instead; the others stay the bits they are
        private static bool Flat(Program p, Block b, int[] uses, int[] defs)
        {
            for (int i = 2; i < b.Ops.Count; i++)
            {
                Op c = b.Ops[i]; if (c.Kind != OpKind.Extern || c.X.Module != "UnityEngineVector3" || c.X.Name != "ctor" || c.A.Length != 4 || !p.Slots[c.A[3]].Free) continue;
                int v = -1, other = -1, reads = 0; bool good = true;
                for (int k = 0; k < 3 && good; k++)
                {
                    int s = c.A[k], from = -1; Op g = null; if (s < uses.Length && p.Slots[s].Free && uses[s] == 1 && defs[s] == 1) for (int j = i - 1; j >= 0; j--) if (b.Ops[j].HasOut && b.Ops[j].Out == s) { g = b.Ops[j]; break; }
                    if (g != null && g.Kind == OpKind.Extern && g.X.Module == "UnityEngineVector3" && g.X.Fx == Fx.Pure && g.X.Name == "get_" + "xyz"[k]) from = g.A[0];
                    if (from >= 0 && (v < 0 || v == from)) { v = from; reads++; } else if (other < 0) other = k; else good = false;
                }
                if (!good || reads != 2 || v == c.A[3] || v >= uses.Length || !p.Slots[v].Free || defs[v] != 1 || p.Slots[v].Type != "UnityEngineVector3" || c.A[other] == v) continue;
                int at = -1, seen = 0; for (int j = 0; j < i; j++) { Op q = b.Ops[j]; if (q.HasOut && q.Out == v) { at = j; seen = 0; } if (at >= 0 && j > at) for (int k = 0; k < (q.Kind == OpKind.Call ? 0 : q.InCount); k++) if (q.A[k] == v) seen++; if (q.Kind == OpKind.Call || q.Kind == OpKind.Extern && (q.X.Fx == Fx.Barrier || q.X.Clock)) at = -1; }
                if (at < 0 || seen != uses[v]) continue;
                int o = c.A[3], w = c.A[other]; uint origin = c.Origin; b.Ops[i] = p.MakeExtern(ExternInfo.Get("UnityEngineVector3.__set_" + "xyz"[other] + "__SystemSingle"), new[] { v, w }, origin); b.Ops.Insert(i + 1, Op.Copy(v, o, origin));
                for (int k = 0; k < 3; k++) if (k != other) uses[c.A[k]] = 0; defs[v]++; uses[v] = 99; return true;
            }
            return false;
        }

        private static bool Vector(string m) => m == "UnityEngineVector3" || m == "UnityEngineVector2" || m == "UnityEngineVector4";
        private static Group Join(List<Group> open, string name, int a, int b, bool sa, bool sb, string module)
        {
            foreach (Group g in open) if (g.Name == name && g.A == a && g.B == b && g.ScalarA == sa && g.ScalarB == sb) return g;
            var n = new Group { Name = name, A = a, B = b, ScalarA = sa, ScalarB = sb, Module = module }; open.Add(n); return n;
        }
    }
}
