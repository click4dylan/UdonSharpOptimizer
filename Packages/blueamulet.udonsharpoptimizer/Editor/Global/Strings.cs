using System;
using System.Collections.Generic;
using System.Text;
using UdonSharp.Compiler.Symbols;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// Chains of string concatenation become the call with the most arguments, constant pieces are joined at compile time, and a
    /// string.Format whose holes are plain ("{0}") and whose values are numbers, bools, chars or strings becomes a concatenation.
    /// The characters are the same: Concat and a plain hole both use ToString() with the current culture, and null gives nothing in both.
    /// </summary>
    internal static class Strings
    {
        private static readonly HashSet<string> Plain = new HashSet<string> { "SystemString", "SystemSingle", "SystemDouble", "SystemInt32", "SystemUInt32", "SystemInt64", "SystemUInt64", "SystemInt16", "SystemUInt16", "SystemByte", "SystemSByte", "SystemChar", "SystemBoolean" };

        private struct Piece { public int Slot; public string Text; }

        public static int Run(Program p, OptimizerSettings set)
        {
            int text = -1; foreach (Slot s in p.Slots) if (s.Type == "SystemString" && s.Value.UserType.UdonType.SystemType == typeof(string)) { text = s.Id; break; }
            if (text < 0) return 0; TypeSymbol type = p.Slots[text].Value.UserType; int n = 0; Liveness live = null; var now = new ulong[p.Words];
            foreach (Block b in p.AllBlocks())
            {
                bool any = false; foreach (Op op in b.Ops) if (IsJoin(p, op)) { any = true; break; }
                if (!any) continue; live = live ?? new Liveness(p); if (now.Length < live.Seen.Length) now = new ulong[live.Seen.Length];
                for (int i = b.Ops.Count - 1; i >= 0; i--)
                {
                    Op op = b.Ops[i]; if (!IsJoin(p, op)) continue;
                    var used = new List<int> { i }; var pieces = new List<Piece>(); Expand(p, b, i, pieces, used, live, now);
                    // neighbouring constants are one
                    var a = new List<Piece>();
                    foreach (Piece q in pieces) if (q.Text != null && a.Count > 0 && a[a.Count - 1].Text != null) a[a.Count - 1] = new Piece { Text = a[a.Count - 1].Text + q.Text }; else a.Add(q);
                    a.RemoveAll(q => q.Text == "");
                    int o = op.Out; uint at = op.Origin; var made = new List<Op>(); int Const(string s) => p.Constant(type, s);
                    if (a.Count == 0 || a.Count == 1 && a[0].Text != null) made.Add(Op.Copy(Const(a.Count == 0 ? "" : a[0].Text), o, at));
                    else
                    {
                        if (a.Count == 1) a.Add(new Piece { Text = "" });
                        int was = 0, will = 0; foreach (int k in used) was += Cost(b.Ops[k].X); int left = a.Count; will += Joined(Math.Min(4, left)); left -= 4; while (left > 0) { will += Joined(Math.Min(4, left + 1)); left -= 3; }
                        foreach (Piece q in a) if (q.Text == null && p.Slots[q.Slot].Type != "SystemString") will += 100;
                        if (will >= was) continue;
                        var slots = new List<int>(); bool known = true;
                        foreach (Piece q in a)
                        {
                            if (q.Text != null) { slots.Add(Const(q.Text)); continue; } string t = p.Slots[q.Slot].Type; if (t == "SystemString") { slots.Add(q.Slot); continue; }
                            // Concat on objects sends every one through the SDK's filter: the number's own ToString and strings only are cheaper, and the characters the same
                            ExternInfo say; try { say = ExternInfo.Get(t + ".__ToString__SystemString"); } catch (Exception) { known = false; break; }
                            int s = p.NewSlot(text, "opt"); made.Add(p.MakeExtern(say, new[] { q.Slot, s }, at)); slots.Add(s);
                        }
                        if (!known) continue; int acc = -1;
                        while (slots.Count > 0)
                        {
                            var g = new List<int>(); if (acc >= 0) g.Add(acc); while (g.Count < 4 && slots.Count > 0) { g.Add(slots[0]); slots.RemoveAt(0); }
                            int to = slots.Count == 0 ? o : p.NewSlot(text, "opt"); string sig = g.Count == 2 ? "SystemString.__op_Addition__SystemString_SystemString__SystemString" : "SystemString.__Concat__" + string.Join("_", g.ConvertAll(_ => "SystemString")) + "__SystemString";
                            g.Add(to); made.Add(p.MakeExtern(ExternInfo.Get(sig), g.ToArray(), at)); acc = to;
                        }
                    }
                    used.Sort(); b.Ops.RemoveAt(i); b.Ops.InsertRange(i, made); for (int k = used.Count - 2; k >= 0; k--) { b.Ops.RemoveAt(used[k]); i--; }
                    n++; if (p.Words > live.Seen.Length) { now = new ulong[p.Words]; live = new Liveness(p); } // what goes away here is used in this block only, so the rest stays right
                }
            }
            return n;
        }

        // measured in the editor's VM, ns
        private static int Joined(int n) => n <= 2 ? 114 : n == 3 ? 134 : 153;
        private static int Cost(ExternInfo x) => x.Name == "Format" ? 140 + 90 * (x.Params.Length - 1) : x.Name == "Concat" && x.Params[0] == "SystemObject" ? (x.Params.Length == 2 ? 323 : 367) : Joined(x.Params.Length);

        private static bool IsJoin(Program p, Op op)
        {
            if (op.Kind != OpKind.Extern || op.X.Module != "SystemString" || !op.HasOut) return false;
            if (op.X.Name == "op_Addition") return true;
            if (op.X.Name == "Concat") { if (op.X.Params.Length < 2) return false; for (int k = 0; k < op.InCount; k++) if (!Plain.Contains(p.Slots[op.A[k]].Type) && !(p.Slots[op.A[k]].Const && p.Slots[op.A[k]].Default == null)) return false; return true; }
            return op.X.Name == "Format" && op.X.Params[0] == "SystemString" && (op.X.Params.Length < 2 || op.X.Params[1] == "SystemObject") && Holes(p, op) != null;
        }

        /// <summary>The pieces of a format with plain holes only; null if it has anything else.</summary>
        private static List<Piece> Holes(Program p, Op op)
        {
            Slot f = p.Slots[op.A[0]]; if (!f.Const || !(f.Default is string s)) return null; var r = new List<Piece>(); var t = new StringBuilder();
            for (int i = 0; i < s.Length; i++)
            {
                char c = s[i];
                if (c == '{' && i + 1 < s.Length && s[i + 1] == '{' || c == '}' && i + 1 < s.Length && s[i + 1] == '}') { t.Append(c); i++; continue; }
                if (c == '}') return null; if (c != '{') { t.Append(c); continue; }
                if (i + 2 >= s.Length || s[i + 2] != '}' || s[i + 1] < '0' || s[i + 1] > '9') return null; int k = s[i + 1] - '0' + 1; if (k >= op.InCount || !Plain.Contains(p.Slots[op.A[k]].Type)) return null;
                r.Add(new Piece { Text = t.ToString() }); t.Clear(); r.Add(Of(p, op.A[k])); i += 2;
            }
            r.Add(new Piece { Text = t.ToString() }); return r;
        }

        private static Piece Of(Program p, int slot)
        {
            Slot s = p.Slots[slot]; if (!s.Const || (s.Value.Flags & UdonSharp.Compiler.Emit.Value.ValueFlags.UdonThis) != 0) return new Piece { Slot = slot };
            // the text of these does not depend on the culture
            switch (s.Default) { case null: return s.System.IsValueType ? new Piece { Slot = slot } : new Piece { Text = "" }; case string t: return new Piece { Text = t }; case char c: return new Piece { Text = c.ToString() }; case bool v: return new Piece { Text = v ? "True" : "False" }; case int i when i >= 0: return new Piece { Text = i.ToString(System.Globalization.CultureInfo.InvariantCulture) }; default: return new Piece { Slot = slot }; }
        }

        private static void Expand(Program p, Block b, int i, List<Piece> pieces, List<int> used, Liveness live, ulong[] now)
        {
            Op op = b.Ops[i]; List<Piece> own = op.X.Name == "Format" ? Holes(p, op) : null; if (own == null) { own = new List<Piece>(); for (int k = 0; k < op.InCount; k++) own.Add(Of(p, op.A[k])); }
            foreach (Piece q in own)
            {
                if (q.Text != null) { pieces.Add(q); continue; }
                int j = used.Count < 24 ? Maker(p, b, q.Slot, i, used[0], op, live, now) : -1;
                if (j < 0) { pieces.Add(q); continue; }
                used.Add(j); Expand(p, b, j, pieces, used, live, now);
            }
        }

        // the join that made this passing text, if nothing else reads it and its own pieces are the same still when the outermost join runs
        private static int Maker(Program p, Block b, int slot, int i, int root, Op user, Liveness live, ulong[] now)
        {
            if (!p.Slots[slot].Free || p.Slots[slot].Type != "SystemString") return -1; int uses = 0; for (int k = 0; k < user.InCount; k++) if (user.A[k] == slot) uses++; if (uses != 1) return -1;
            if (user.Out != slot) { live.Out(b, now); for (int k = b.Ops.Count - 1; k > i; k--) live.Step(b.Ops[k], now); if (Bits.Has(now, slot)) return -1; }
            int j = i - 1; for (; j >= 0; j--) { Op q = b.Ops[j]; if (q.Kind == OpKind.Call) return -1; if (q.HasOut && q.Out == slot) break; foreach (int a in q.A) if (a == slot) return -1; }
            if (j < 0 || !IsJoin(p, b.Ops[j])) return -1; Op m = b.Ops[j]; bool plain = true; for (int k = 0; k < m.InCount; k++) if (!Plain.Contains(p.Slots[m.A[k]].Type)) plain = false;
            for (int k = j + 1; k < root; k++)
            {
                Op q = b.Ops[k]; if (q.Kind == OpKind.Call || q.Kind == OpKind.Extern && (q.X.Fx == Fx.Barrier || q.X.Clock || !plain && q.X.Fx >= Fx.WriteArray)) return -1;
                for (int a = 0; a < q.A.Length; a++) { bool writes = q.HasOut && a == q.A.Length - 1 || q.Kind == OpKind.Extern && (q.Writes >> a & 1) != 0; if (writes) for (int c = 0; c < m.InCount; c++) if (m.A[c] == q.A[a]) return -1; }
            }
            return j;
        }
    }
}
