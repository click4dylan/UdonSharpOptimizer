using System;
using System.Collections.Generic;
using VRC.Udon.Common;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// Goes forward over each method with what is known at every point: which variable holds the same value as another or as a constant,
    /// and which results are already there. Uses are led to the oldest holder, repeated work becomes a copy, constant work its result,
    /// and a branch whose outcome is known on the way in is skipped.
    /// </summary>
    internal sealed class Propagate
    {
        private struct Key : IEquatable<Key>
        {
            public int X, A, B, C, D, E;
            public bool Equals(Key o) => X == o.X && A == o.A && B == o.B && C == o.C && D == o.D && E == o.E;
            public override bool Equals(object o) => o is Key k && Equals(k);
            public override int GetHashCode() => ((((X * 31 + A) * 31 + B) * 31 + C) * 31 + D) * 31 + E;
            public bool Uses(int s) => A == s || B == s || C == s || D == s || E == s;
        }
        private struct Holder { public int Slot; public Fx Fx; public ExternInfo X; }

        private sealed class Facts
        {
            public readonly Dictionary<int, int> Same = new Dictionary<int, int>();
            public readonly Dictionary<Key, Holder> Done = new Dictionary<Key, Holder>();
            public Facts Clone() { var f = new Facts(); foreach (var kv in Same) f.Same.Add(kv.Key, kv.Value); foreach (var kv in Done) f.Done.Add(kv.Key, kv.Value); return f; }
            public int Rep(int s) => Same.TryGetValue(s, out int r) ? r : s;
            /// <summary>Keeps what both know. True if something was lost.</summary>
            public bool Meet(Facts o)
            {
                List<int> a = null; List<Key> b = null;
                foreach (var kv in Same) if (!o.Same.TryGetValue(kv.Key, out int r) || r != kv.Value) (a ?? (a = new List<int>())).Add(kv.Key);
                foreach (var kv in Done) if (!o.Done.TryGetValue(kv.Key, out Holder h) || h.Slot != kv.Value.Slot) (b ?? (b = new List<Key>())).Add(kv.Key);
                if (a != null) foreach (int k in a) Same.Remove(k);
                if (b != null) foreach (Key k in b) Done.Remove(k);
                return a != null || b != null;
            }
        }

        private readonly Program p; private readonly OptimizerSettings set; private readonly List<Slot> slots;
        private int yes = -1, no = -1;
        public int Changes;
        private readonly List<int> drop = new List<int>(); private readonly List<Key> dropKeys = new List<Key>();
        private readonly UdonHeap heap = new UdonHeap(16u);

        public Propagate(Program p, OptimizerSettings set) { this.p = p; this.set = set; slots = p.Slots; }

        private bool IsBool(int s) => slots[s].Type == "SystemBoolean";
        private int Truth(int like, bool v) { if (v) { if (yes < 0) yes = p.Constant(slots[like].Value.UserType, true); return yes; } if (no < 0) no = p.Constant(slots[like].Value.UserType, false); return no; }
        private bool Is(int s, bool v) => slots[s].Const && slots[s].Default is bool b && b == v;

        public void Run(Method m)
        {
            List<Block> order = Flow.ReversePostorder(m);
            var into = new Dictionary<Block, Facts>(); var roots = new HashSet<Block>(m.Exports) { m.Entry };
            foreach (Block r in roots) into[r] = new Facts();
            // a block is looked at again only if something it starts from was lost since: with the same start it says the same, and that is already known behind it
            bool again = true; int rounds = 0; var dirty = new HashSet<Block>(into.Keys);
            while (again)
            {
                again = false; if (++rounds > 40) return;
                foreach (Block b in order)
                {
                    if (!dirty.Remove(b)) continue; Facts f = into[b].Clone();
                    foreach (Op op in b.Ops) Transfer(op, f);
                    foreach (var e in Edges(b, f))
                    {
                        if (roots.Contains(e.to)) continue;
                        if (!into.TryGetValue(e.to, out Facts t)) { into[e.to] = e.f.Clone(); again = true; dirty.Add(e.to); }
                        else if (t.Meet(e.f)) { again = true; dirty.Add(e.to); }
                    }
                }
            }
            foreach (Block b in order) if (into.TryGetValue(b, out Facts f)) Rewrite(b, f.Clone(), into);
        }

        private IEnumerable<(Block to, Facts f, bool taken)> Edges(Block b, Facts f)
        {
            if (b.Term != TermKind.Branch) { foreach (Block s in b.Succ()) yield return (s, f, true); yield break; }
            Facts t = f.Clone(); Learn(t, b.Cond, true); yield return (b.Next, t, true);
            Learn(f, b.Cond, false); yield return (b.Else, f, false);
        }

        // a branch tells the value of what it tested, and of what that was the opposite of
        private void Learn(Facts f, int cond, bool v)
        {
            int c = f.Rep(cond), k = Truth(cond, v); if (slots[c].Const) return;
            f.Same[c] = k; drop.Clear(); foreach (var kv in f.Same) if (kv.Value == c) drop.Add(kv.Key); foreach (int s in drop) f.Same[s] = k;
            int other = -1; foreach (var kv in f.Done) if (kv.Value.Slot == c && kv.Value.X.Signature == "SystemBoolean.__op_UnaryNegation__SystemBoolean__SystemBoolean") { other = kv.Key.A; break; }
            if (other >= 0 && !slots[other].Const && !f.Same.ContainsKey(other)) f.Same[other] = Truth(cond, !v);
            // and of its opposite, and of a whole number that was compared with a constant
            int a = -1, b = -1; drop.Clear();
            foreach (var kv in f.Done)
            {
                if (kv.Key.A == c && kv.Value.X.Signature == "SystemBoolean.__op_UnaryNegation__SystemBoolean__SystemBoolean") drop.Add(kv.Value.Slot);
                if (kv.Value.Slot == c && (kv.Value.X.Module == "SystemInt32" || kv.Value.X.Module == "SystemUInt32") && kv.Value.X.Name == (v ? "op_Equality" : "op_Inequality")) { a = kv.Key.A; b = kv.Key.B; }
            }
            foreach (int s in drop) if (!slots[s].Const && !f.Same.ContainsKey(s)) f.Same[s] = Truth(cond, !v);
            if (a >= 0 && slots[a].Const != slots[b].Const) { if (slots[a].Const) { int t = a; a = b; b = t; } if (slots[a].Type == slots[b].Type && !f.Same.ContainsKey(a)) f.Same[a] = b; }
        }

        private void Kill(Facts f, int s)
        {
            f.Same.Remove(s); int heir = -1; drop.Clear();
            foreach (var kv in f.Same) if (kv.Value == s) drop.Add(kv.Key);
            // those that had the same value as s still have it among themselves
            foreach (int k in drop) if (heir < 0 || slots[k].Shared && !slots[heir].Shared) heir = k;
            foreach (int k in drop) if (k == heir) f.Same.Remove(k); else f.Same[k] = heir;
            dropKeys.Clear(); foreach (var kv in f.Done) if (kv.Value.Slot == s || kv.Key.Uses(s)) dropKeys.Add(kv.Key);
            foreach (Key k in dropKeys) f.Done.Remove(k);
        }
        /// <summary>A field was written: what was read by its name from another program is out of date if that program is this one.</summary>
        private void Named(Facts f, int s)
        {
            if (!slots[s].Shared && !slots[s].Fixed) return; dropKeys.Clear();
            foreach (var kv in f.Done) if (kv.Value.Fx == Fx.ReadProgram && !(kv.Key.B >= 0 && slots[kv.Key.B].Const && slots[kv.Key.B].Default is string name && name != slots[s].Name)) dropKeys.Add(kv.Key);
            foreach (Key k in dropKeys) f.Done.Remove(k);
        }
        private void Forget(Facts f, Predicate<Holder> which) { dropKeys.Clear(); foreach (var kv in f.Done) if (which(kv.Value)) dropKeys.Add(kv.Key); foreach (Key k in dropKeys) f.Done.Remove(k); }

        private bool KeyOf(Op op, Facts f, out Key k)
        {
            k = new Key { X = op.X.Id, A = -1, B = -1, C = -1, D = -1, E = -1 }; int n = op.InCount; if (n > 5 || op.Writes != 0 || !op.X.HasOut) return false;
            for (int i = 0; i < n; i++) { int r = f.Rep(op.A[i]); if (i == 0) k.A = r; else if (i == 1) k.B = r; else if (i == 2) k.C = r; else if (i == 3) k.D = r; else k.E = r; }
            if (op.X.Commutative && k.A > k.B) { int t = k.A; k.A = k.B; k.B = t; }
            return true;
        }
        private static bool Remembered(Fx x) => x == Fx.Pure || x == Fx.PureThrows || x == Fx.ReadArray || x == Fx.ReadFrame || x == Fx.ReadWorld || x == Fx.ReadProgram;
        private const string V3 = "UnityEngineVector3.", V2 = "UnityEngineVector2.";

        /// <summary>What is known after an operation.</summary>
        private void Transfer(Op op, Facts f)
        {
            if (op.Kind == OpKind.Copy)
            {
                int s = op.A[0], d = op.A[1], r = f.Rep(s); if (r == d || f.Rep(d) == r) return;
                Kill(f, d); r = f.Rep(s); if (r == d) return;
                Slot a = slots[r], b = slots[d];
                // later uses rather read the variable with a name than a passing one, which then need not be kept
                if (a.Free && !b.Free && a.Type == b.Type) { drop.Clear(); foreach (var kv in f.Same) if (kv.Value == r) drop.Add(kv.Key); foreach (int k in drop) f.Same[k] = d; f.Same[r] = d; Rehome(f, r, d); }
                else f.Same[d] = r;
                Named(f, d);
                return;
            }
            if (op.Kind == OpKind.Call)
            {
                Method c = op.Callee;
                if (c.Barrier) { f.Same.Clear(); f.Done.Clear(); return; } if (c.Clock) f.Done.Clear();
                foreach (int s in Bits.Each(c.Written)) { if (s < slots.Count) { Kill(f, s); Named(f, s); } }
                Forget(f, h => h.Fx == Fx.ReadArray && c.WritesArrays || h.Fx == Fx.ReadWorld && h.X.Place && c.WritesWorld);
                return;
            }
            ExternInfo x = op.X;
            if (x.Fx == Fx.Barrier) { f.Same.Clear(); f.Done.Clear(); return; }
            if (x.Clock) f.Done.Clear();
            bool keyed = KeyOf(op, f, out Key key) && Remembered(x.Fx);
            if (keyed && f.Done.TryGetValue(key, out Holder had) && x.HasOut)
            {
                int d = op.Out; if (f.Rep(had.Slot) == f.Rep(d)) return;
                int r0 = f.Rep(had.Slot); Kill(f, d); if (slots[r0].Type == slots[d].Type) f.Same[d] = r0; Named(f, d); return;
            }
            int setKey = -1, setValue = -1;
            if (x.Fx == Fx.WriteArray)
            {
                string el = x.Elements; bool plain = el != null && slots[op.A[0]].System != null && slots[op.A[0]].System.IsArray && slots[op.A[0]].System.GetElementType().IsValueType;
                Forget(f, h => h.Fx == Fx.ReadArray && (!plain || h.X.Elements == null || h.X.Elements == el || !PlainElements(h.X)));
                if (plain && op.A.Length == 3) { setKey = 1; setValue = f.Rep(op.A[2]); }
            }
            else if (x.WritesArrays) Forget(f, h => h.Fx == Fx.ReadArray);
            if (x.Moves) Forget(f, h => h.Fx == Fx.ReadWorld && h.X.Place);
            int part = -1, partValue = -1;
            if (op.Writes == 1 && op.A.Length == 2 && x.Fx == Fx.Pure && x.Name.Length == 5 && x.Name.StartsWith("set_", StringComparison.Ordinal)) { part = op.A[0]; partValue = f.Rep(op.A[1]); }
            for (int k = 0; k < op.A.Length; k++) if ((op.Writes >> k & 1) != 0) { Kill(f, op.A[k]); Named(f, op.A[k]); }
            if (part >= 0 && set.GlobalReuse && partValue != part)
            {
                ExternInfo g = Getter(x.Module, x.Name[4], x.Ret); if (g != null) f.Done[new Key { X = g.Id, A = part, B = -1, C = -1, D = -1, E = -1 }] = new Holder { Slot = partValue, Fx = Fx.Pure, X = g };
            }
            if (x.HasOut)
            {
                int o = op.Out; Kill(f, o); Named(f, o);
                if (keyed && set.GlobalReuse && !key.Uses(o) && f.Done.Count < 160) f.Done[key] = new Holder { Slot = o, Fx = x.Fx, X = x };
                // the parts of a vector that was just put together
                if (x.Name == "ctor" && set.GlobalReuse && x.Fx == Fx.Pure && (x.Module == "UnityEngineVector3" || x.Module == "UnityEngineVector2" || x.Module == "UnityEngineVector4" || x.Module == "UnityEngineQuaternion"))
                    for (int k = 0; k < x.Params.Length; k++)
                    {
                        int r = k == 0 ? key.A : k == 1 ? key.B : k == 2 ? key.C : key.D; if (r == o) continue;
                        ExternInfo g = Getter(x.Module, "xyzw"[k], "SystemSingle"); if (g != null) f.Done[new Key { X = g.Id, A = o, B = -1, C = -1, D = -1, E = -1 }] = new Holder { Slot = r, Fx = Fx.Pure, X = g };
                    }
            }
            if (setKey > 0 && set.GlobalReuse && f.Done.Count < 160)
            {
                ExternInfo g = ExternInfo.Get(x.Module + ".__Get__SystemInt32__" + x.Params[1]);
                if (slots[setValue].Type == x.Params[1]) f.Done[new Key { X = g.Id, A = f.Rep(op.A[0]), B = f.Rep(op.A[1]), C = -1, D = -1, E = -1 }] = new Holder { Slot = setValue, Fx = Fx.ReadArray, X = g };
            }
        }

        private static bool PlainElements(ExternInfo x) { string e = x.Ret; return e == "SystemSingle" || e == "SystemInt32" || e == "SystemBoolean" || e == "SystemDouble" || e == "SystemByte" || e == "SystemInt16" || e == "SystemUInt16" || e == "SystemUInt32" || e == "SystemInt64" || e == "UnityEngineVector3" || e == "UnityEngineVector2" || e == "UnityEngineVector4" || e == "UnityEngineQuaternion" || e == "UnityEngineColor"; }
        private static ExternInfo Getter(string module, char c, string type) { if ("xyzw".IndexOf(c) < 0 || module.IndexOf("Int", StringComparison.Ordinal) > 0) return null; return ExternInfo.Get(module + ".__get_" + c + "__" + type); }
        // results held by a passing variable are held by the named one as well
        private void Rehome(Facts f, int from, int to)
        {
            dropKeys.Clear(); foreach (var kv in f.Done) if ((kv.Value.Slot == from || kv.Key.Uses(from)) && !kv.Key.Uses(to)) dropKeys.Add(kv.Key);
            foreach (Key k in dropKeys) { Holder h = f.Done[k]; f.Done.Remove(k); if (h.Slot == from) h.Slot = to; Key n = k; if (n.A == from) n.A = to; if (n.B == from) n.B = to; if (n.C == from) n.C = to; if (n.D == from) n.D = to; if (n.E == from) n.E = to; if (!n.Uses(h.Slot)) f.Done[n] = h; }
        }

        // ------------------------------------------------------------------ changing the code

        private bool Readable(int wanted, int instead)
        {
            // a copy takes over the kind of box as well, so whoever reads the source finds exactly what the copy would have held
            return set.GlobalUpcast || slots[wanted].Type == slots[instead].Type;
        }

        private void Rewrite(Block b, Facts f, Dictionary<Block, Facts> into)
        {
            for (int i = 0; i < b.Ops.Count; i++)
            {
                Op op = b.Ops[i];
                if (op.Kind == OpKind.Copy)
                {
                    int r = f.Rep(op.A[0]);
                    if (r == op.A[1] || f.Rep(op.A[1]) == r) { b.Ops.RemoveAt(i--); Changes++; continue; }
                    if (r != op.A[0] && Readable(op.A[0], r)) { op.A[0] = r; Changes++; }
                    Transfer(op, f); continue;
                }
                if (op.Kind == OpKind.Call) { Transfer(op, f); continue; }
                ExternInfo x = op.X;
                bool copied = false;
                for (int k = 0; k < op.InCount; k++)
                {
                    int s = op.A[k], r = f.Rep(s); if (r == s || (op.Writes >> k & 1) != 0) continue;
                    if (k == 0 && x.Instance && slots[s].System != null && slots[s].System.IsValueType) { if (x.Fx == Fx.Barrier || x.WritesInstanceIfStruct || x.HasOut && r == op.Out) continue; } // it is written back after the result
                    if (!Readable(s, r)) continue;
                    if (!copied) { copied = true; op.A = (int[])op.A.Clone(); }
                    op.A[k] = r; Changes++;
                }
                if (set.GlobalCompare && x.Module == "UnityEngineObject" && x.N == 3 && x.Ret == "SystemBoolean" && (x.Name == "op_Equality" || x.Name == "op_Inequality"))
                {
                    // x != null is what the conversion to bool says; that has one object less to look at
                    int of = Null(op.A[1]) ? op.A[0] : Null(op.A[0]) ? op.A[1] : -1; ExternInfo yesno = ExternInfo.Get("UnityEngineObject.__op_Implicit__UnityEngineObject__SystemBoolean");
                    if (of >= 0 && !Null(of) && (x.Name == "op_Inequality" || i == b.Ops.Count - 1 && b.Term == TermKind.Branch && b.Cond == op.Out))
                    {
                        if (x.Name == "op_Inequality") b.Ops[i] = p.MakeExtern(yesno, new[] { of, op.Out }, op.Origin);
                        else { int t = p.NewSlot(op.Out, "opt"); b.Ops[i] = p.MakeExtern(ExternInfo.Get("SystemBoolean.__op_UnaryNegation__SystemBoolean__SystemBoolean"), new[] { t, op.Out }, op.Origin); b.Ops.Insert(i, p.MakeExtern(yesno, new[] { of, t }, op.Origin)); }
                        Changes++; i--; continue;
                    }
                }
                if (set.GlobalPack && x.Name == "ctor") { List<Op> v = Pack(op, f, b, i); if (v != null) { float was = Price.Of(p, op); foreach (Op q in v) was -= Price.Of(p, q); p.Note(Kind.Vector, op.Origin, was); b.Ops.RemoveAt(i); b.Ops.InsertRange(i, v); Changes++; i--; continue; } }
                Op n = Simplify(op, f, b, i);
                if (n != null) { b.Ops[i] = n; Changes++; Transfer(op, f); if (n.Kind == OpKind.Copy) { int r = f.Rep(n.A[0]); } continue; }
                Transfer(op, f);
            }
            // the end of the block
            if (b.Term == TermKind.Branch)
            {
                int r = f.Rep(b.Cond); if (r != b.Cond && IsBool(r)) { b.Cond = r; Changes++; }
                for (int guard = 0; guard < 4 && !slots[b.Cond].Const && set.GlobalBranches; guard++)
                {
                    int of = -1; foreach (var kv in f.Done) if (kv.Value.Slot == b.Cond && kv.Value.X.Signature == "SystemBoolean.__op_UnaryNegation__SystemBoolean__SystemBoolean") { of = kv.Key.A; break; }
                    if (of < 0 || of == b.Cond) break;
                    b.Cond = of; Block t = b.Next; b.Next = b.Else; b.Else = t; Changes++;
                }
                if (slots[b.Cond].Const && slots[b.Cond].Default is bool v) { p.Note(Kind.KnownTest, b.Origin, Price.Branch); b.Term = TermKind.Goto; if (!v) b.Next = b.Else; b.Else = null; Changes++; }
            }
            if (!set.GlobalBranches || b.Term != TermKind.Goto && b.Term != TermKind.Branch) return;
            var edges = new List<(Block to, Facts f, bool taken)>(); foreach (var e in Edges(b, f)) edges.Add((e.to, e.f, e.taken));
            foreach (var e in edges)
            {
                // the block that comes next only copies and tests something whose value is known from here
                Block to = e.to; Facts g = null; List<Op> carried = null; int hops = 0;
                while (hops++ < 8 && to.Term == TermKind.Branch && to.Ops.Count <= 2 && to.Tags.Count == 0 && !to.PushExit && to != b)
                {
                    bool cheap = true; foreach (Op o in to.Ops) if (o.Kind != OpKind.Copy) cheap = false; if (!cheap) break;
                    Facts h = (g ?? e.f).Clone(); foreach (Op o in to.Ops) Transfer(o, h);
                    int r = h.Rep(to.Cond); if (!slots[r].Const || !(slots[r].Default is bool v)) break;
                    if (to.Ops.Count > 0) { carried = carried ?? new List<Op>(); foreach (Op o in to.Ops) carried.Add(o.Clone()); }
                    Learn(h, to.Cond, v); g = h; to = v ? to.Next : to.Else;
                }
                if (to == e.to) continue;
                if (carried != null) { Block via = p.NewBlock(b.Method); via.Ops.AddRange(carried); via.Term = TermKind.Goto; via.Next = to; via.Origin = b.Origin; via.Index = b.Index; to = via; }
                if (b.Term == TermKind.Goto || e.taken) b.Next = to; else b.Else = to; Changes++;
            }
        }

        // ------------------------------------------------------------------ one operation

        private Op Simplify(Op op, Facts f, Block b, int at)
        {
            ExternInfo x = op.X; if (!x.HasOut) return null; int o = op.Out;
            if (x.Name == "get_Length" && slots[op.A[0]].Length >= 0) { int c = p.Constant(slots[o].Value.UserType, slots[op.A[0]].Length); if (c >= 0) { p.Note(Kind.Length, op.Origin, Price.Of(p, op), slots[op.A[0]].Name); return Op.Copy(c, o, op.Origin); } }
            if (x.Module == "SystemObject" && x.N == 3 && (x.Name == "op_Equality" || x.Name == "op_Inequality"))
            {
                int of = Null(op.A[1]) ? op.A[0] : Null(op.A[0]) ? op.A[1] : -1;
                if (of >= 0 && slots[of].Length >= -1) { bool none = slots[of].Length < 0; p.Note(Kind.NullTest, op.Origin, Price.Of(p, op), slots[of].Name); return Op.Copy(Truth(o, none == (x.Name == "op_Equality")), o, op.Origin); }
            }
            if (set.GlobalReuse && Remembered(x.Fx) && KeyOf(op, f, out Key key) && f.Done.TryGetValue(key, out Holder h) && slots[h.Slot].Type == slots[o].Type)
            {
                int r = f.Rep(h.Slot); if (slots[r].Type != slots[o].Type) r = h.Slot;
                if (Cheap(slots[o]) || slots[r].Const && false || CopyWillGo(b, at, r, o)) { p.Note(Kind.Repeated, op.Origin, Price.Of(p, op)); return Op.Copy(r, o, op.Origin); }
            }
            if (!set.GlobalFold) return null;
            if (x.Foldable)
            {
                bool all = true; for (int k = 0; k < op.InCount && all; k++) all = slots[op.A[k]].Const && slots[op.A[k]].Default != null && (slots[op.A[k]].Value.Flags & UdonSharp.Compiler.Emit.Value.ValueFlags.UdonThis) == 0;
                if (all) { int c = Fold(op); if (c >= 0) { p.Note(Kind.Constant, op.Origin, Price.Of(p, op)); return Op.Copy(c, o, op.Origin); } }
            }
            if (x.Signature == "SystemConvert.__ToSingle__SystemDouble__SystemSingle") foreach (var kv in f.Done) if (kv.Value.X.Signature == "SystemConvert.__ToDouble__SystemSingle__SystemDouble" && f.Rep(kv.Value.Slot) == f.Rep(op.A[0]) && slots[kv.Key.A].Type == slots[o].Type) return Op.Copy(kv.Key.A, o, op.Origin);
            if (set.GlobalCompare) { Op v = Narrow(op, f); if (v != null) return v; }
            return Exact(op, f);
        }

        // (int)someByte == 3: compared as a byte, without the conversion
        private Op Narrow(Op op, Facts f)
        {
            ExternInfo x = op.X; if (x.Module != "SystemInt32" || x.Ret != "SystemBoolean" || x.N != 3) return null; int a = Wide(f, op.A[0], out string ta), b = Wide(f, op.A[1], out string tb);
            if (a < 0 && b < 0) return null; string t = ta ?? tb; if (ta != null && tb != null && ta != tb) return null;
            if (a < 0) { a = Small(op.A[0], t, slots[b].Value.UserType); if (a < 0) return null; } else if (b < 0) { b = Small(op.A[1], t, slots[a].Value.UserType); if (b < 0) return null; }
            try { return p.MakeExtern(ExternInfo.Get(t + ".__" + x.Name + "__" + t + "_" + t + "__SystemBoolean"), new[] { a, b, op.Out }, op.Origin); } catch (Exception) { return null; }
        }
        private int Wide(Facts f, int s, out string type)
        {
            type = null; int r = f.Rep(s); if (slots[r].Const) return -1;
            foreach (var kv in f.Done) if (kv.Value.X.Module == "SystemConvert" && kv.Value.X.Name == "ToInt32" && kv.Value.X.Fx == Fx.Pure && kv.Value.X.Params[0] != "SystemBoolean" && kv.Value.X.Params[0] != "SystemInt32" && f.Rep(kv.Value.Slot) == r && slots[kv.Key.A].Type == kv.Value.X.Params[0]) { type = kv.Value.X.Params[0]; return kv.Key.A; }
            return -1;
        }
        private int Small(int s, string t, UdonSharp.Compiler.Symbols.TypeSymbol type)
        {
            if (!slots[s].Const || !(slots[s].Default is int v)) return -1;
            switch (t)
            {
                case "SystemByte": return v >= 0 && v <= 255 ? p.Constant(type, (byte)v) : -1;
                case "SystemSByte": return v >= -128 && v <= 127 ? p.Constant(type, (sbyte)v) : -1;
                case "SystemInt16": return v >= -32768 && v <= 32767 ? p.Constant(type, (short)v) : -1;
                case "SystemUInt16": return v >= 0 && v <= 65535 ? p.Constant(type, (ushort)v) : -1;
                case "SystemChar": return v >= 0 && v <= 65535 ? p.Constant(type, (char)v) : -1;
                default: return -1;
            }
        }

        private static bool Cheap(Slot s) => s.System != null && s.System.IsPrimitive;

        // a copy of a struct or a reference costs more than most externs: only where every use can read the old holder instead
        private bool CopyWillGo(Block b, int at, int from, int to)
        {
            if (!slots[to].Free) return false; int uses = 0;
            for (int i = at + 1; i < b.Ops.Count; i++)
            {
                Op op = b.Ops[i];
                if (op.Kind == OpKind.Call) return Dead(b, i, to);
                for (int k = 0; k < op.A.Length; k++)
                {
                    bool result = op.HasOut && k == op.A.Length - 1;
                    if (op.A[k] == to) { if (result) return true; if ((op.Writes >> k & 1) != 0) return false; if (op.Kind == OpKind.Extern && k == 0 && op.X.Instance && slots[to].System.IsValueType && (op.X.WritesInstanceIfStruct || op.X.Fx == Fx.Barrier || op.HasOut && op.Out == from)) return false; uses++; }
                }
                if (op.HasOut && op.Out == from || WritesTo(op, from)) return Dead(b, i, to);
                if (op.Kind == OpKind.Extern && op.X.Fx == Fx.Barrier) return Dead(b, i, to);
            }
            return Dead(b, b.Ops.Count - 1, to);
        }
        private static bool WritesTo(Op op, int s) { if (op.Kind != OpKind.Extern) return false; for (int k = 0; k < op.A.Length; k++) if ((op.Writes >> k & 1) != 0 && op.A[k] == s) return true; return false; }
        public Liveness Live;
        private bool Dead(Block b, int after, int s)
        {
            if (Live == null || !Live.In.ContainsKey(b) || (s >> 6) >= Live.Seen.Length) return false;
            foreach (Block n in b.Succ()) if (!Live.In.ContainsKey(n)) return false;
            var live = new ulong[Live.Seen.Length]; Live.Out(b, live); bool now = Bits.Has(live, s);
            for (int i = b.Ops.Count - 1; i > after; i--)
            {
                Op op = b.Ops[i]; if (op.Kind == OpKind.Call) { if (Bits.Has(Live.In[op.Callee.Entry], s)) now = true; continue; }
                if (op.HasOut && op.Out == s) now = false; for (int k = 0; k < op.InCount; k++) if (op.A[k] == s) now = true;
            }
            return !now;
        }

        private int Fold(Op op)
        {
            if ((op.X.Name == "op_LeftShift" || op.X.Name == "op_RightShift") && !(slots[op.A[1]].Default is int n && n >= 0 && n < 32)) return -1; // up to the processor
            try
            {
                Span<uint> at = stackalloc uint[op.A.Length];
                for (int k = 0; k < op.A.Length; k++) { at[k] = (uint)k; Slot s = slots[op.A[k]]; if (k < op.InCount) heap.SetHeapVariable((uint)k, s.Default, s.System); else heap.InitializeHeapVariable((uint)k, s.System); }
                op.X.Call(heap, at); object v = heap.GetHeapVariable((uint)(op.A.Length - 1));
                if (v == null || v.GetType() != slots[op.Out].System) return -1;
                // which NaN comes out, and whether numbers next to nothing are kept, is up to the processor that runs it
                if (Odd(v)) return -1; for (int k = 0; k < op.InCount; k++) if (Odd(slots[op.A[k]].Default)) return -1;
                return p.Constant(slots[op.Out].Value.UserType, v);
            }
            catch (Exception) { return -1; }
        }

        private bool Reads(string type, int s) => slots[s].Type == type || set.GlobalUpcast && (type == "UnityEngineObject" || type == "SystemObject") && slots[s].System != null && (type == "SystemObject" ? !slots[s].System.IsValueType : typeof(UnityEngine.Object).IsAssignableFrom(slots[s].System) || slots[s].Const && slots[s].Default == null && !slots[s].System.IsValueType);
        // new Vector3(a.x + b.x * t, a.y + b.y * t, a.z + b.z * t): the same operations on the vectors. Each part goes through the same single operations, each rounded to float, on both ways, so the bits are the same.
        private List<Op> Pack(Op op, Facts f, Block b, int at)
        {
            ExternInfo x = op.X; int n = x.Params.Length; if (x.Name != "ctor" || !(x.Module == "UnityEngineVector3" && n == 3 || x.Module == "UnityEngineVector2" && n == 2 || x.Module == "UnityEngineVector4" && n == 4)) return null;
            var parts = new int[n]; for (int k = 0; k < n; k++) parts[k] = f.Rep(op.A[k]);
            var made = new List<Op>(); int v = Whole(f, parts, x.Module, op, made, 0); if (v < 0) return null;
            if (made.Count == 0) { if (v == op.Out || slots[v].Type != slots[op.Out].Type) return null; made.Add(Op.Copy(v, op.Out, op.Origin)); return made; }
            // more than one operation only if those on the parts go away for it
            if (made.Count > 1) for (int k = 0; k < n; k++) if (!slots[op.A[k]].Free || !Dead(b, at, op.A[k])) return null;
            Op last = made[made.Count - 1]; if (last.A[0] == op.Out && false) return null; last.A[last.A.Length - 1] = op.Out; return made;
        }

        /// <summary>The vector whose parts these are: one that is there, or one made by the operations that made the parts.</summary>
        private int Whole(Facts f, int[] parts, string module, Op op, List<Op> made, int depth)
        {
            int n = parts.Length, whole = -1; for (int k = 0; k < n; k++) { int v = PartOf(f, parts[k], module, k); if (v < 0 || k > 0 && v != whole) { whole = -1; break; } whole = v; }
            if (whole >= 0) return whole; if (depth > 3) return -1;
            ExternInfo how = null; int[] a = new int[n], c = new int[n];
            for (int k = 0; k < n; k++)
            {
                Key key = default; ExternInfo w = null; foreach (var kv in f.Done) if (kv.Value.X.Module == "SystemSingle" && kv.Value.X.N == 3 && f.Rep(kv.Value.Slot) == parts[k] && (how == null || kv.Value.X == how)) { key = kv.Key; w = kv.Value.X; break; }
                if (w == null || w.Name != "op_Addition" && w.Name != "op_Subtraction" && w.Name != "op_Multiplication" && w.Name != "op_Division") return -1; how = w; a[k] = f.Rep(key.A); c[k] = f.Rep(key.B);
            }
            bool scalarLeft = false, scalarRight = false; int left, right;
            if (how.Name == "op_Multiplication" || how.Name == "op_Division")
            {
                scalarRight = Array.TrueForAll(c, s => s == c[0]); scalarLeft = !scalarRight && how.Name == "op_Multiplication" && Array.TrueForAll(a, s => s == a[0]); if (!scalarLeft && !scalarRight) return -1;
                left = scalarLeft ? a[0] : Whole(f, a, module, op, made, depth + 1); if (left < 0) return -1; right = scalarRight ? c[0] : Whole(f, c, module, op, made, depth + 1);
            }
            else { left = Whole(f, a, module, op, made, depth + 1); if (left < 0) return -1; right = Whole(f, c, module, op, made, depth + 1); }
            if (right < 0 || made.Count > 3) return -1; string name = how.Name == "op_Multiplication" ? "op_Multiply" : how.Name;
            ExternInfo g; try { g = ExternInfo.Get(module + ".__" + name + "__" + (scalarLeft ? "SystemSingle" : module) + "_" + (scalarRight ? "SystemSingle" : module) + "__" + module); } catch (Exception) { return -1; }
            int to = p.NewSlot(op.Out, "opt"); if (slots[to].Type != module) return -1; made.Add(p.MakeExtern(g, new[] { left, right, to }, op.Origin)); return to;
        }
        private int PartOf(Facts f, int s, string module, int k)
        {
            s = f.Rep(s); foreach (var kv in f.Done) if (kv.Value.X.N == 2 && kv.Value.X.Module == module && kv.Value.X.Name.Length == 5 && kv.Value.X.Name.StartsWith("get_", StringComparison.Ordinal) && kv.Value.X.Name[4] == "xyzw"[k] && f.Rep(kv.Value.Slot) == s && slots[kv.Key.A].Type == module) return kv.Key.A;
            return -1;
        }

        private static bool Odd(object v)
        {
            switch (v)
            {
                case float f: return float.IsNaN(f) || f != 0f && Math.Abs(f) < 1.17549435E-38f;
                case double d: return double.IsNaN(d) || d != 0.0 && Math.Abs(d) < 2.2250738585072014E-308;
                case UnityEngine.Vector2 a: return Odd(a.x) || Odd(a.y);
                case UnityEngine.Vector3 a: return Odd(a.x) || Odd(a.y) || Odd(a.z);
                case UnityEngine.Vector4 a: return Odd(a.x) || Odd(a.y) || Odd(a.z) || Odd(a.w);
                case UnityEngine.Quaternion a: return Odd(a.x) || Odd(a.y) || Odd(a.z) || Odd(a.w);
                case UnityEngine.Color a: return Odd(a.r) || Odd(a.g) || Odd(a.b) || Odd(a.a);
                default: return false;
            }
        }
        private bool Null(int s) => slots[s].Const && slots[s].Default == null && (slots[s].Value.Flags & UdonSharp.Compiler.Emit.Value.ValueFlags.UdonThis) == 0;
        private static bool One(object v) => v is float f && f == 1f || v is double d && d == 1.0 || v is int i && i == 1 || v is uint u && u == 1 || v is long l && l == 1;
        private static bool PlusZero(object v) => v is float f && BitConverter.ToInt32(BitConverter.GetBytes(f), 0) == 0 || v is double d && BitConverter.DoubleToInt64Bits(d) == 0;
        private static bool IntZero(object v) => v is int i && i == 0 || v is uint u && u == 0 || v is long l && l == 0;

        /// <summary>Rules that give the same bits for every input, NaN, infinities and -0 included.</summary>
        private Op Exact(Op op, Facts f)
        {
            ExternInfo x = op.X; int o = op.Out; if (x.Fx != Fx.Pure) return null;
            Op To(int s) => slots[s].Type == slots[o].Type ? Op.Copy(s, o, op.Origin) : null;
            if (x.N == 3 && x.Name.StartsWith("op_", StringComparison.Ordinal) && !x.Instance)
            {
                int a = op.A[0], c = op.A[1]; object va = slots[a].Const ? slots[a].Default : null, vc = slots[c].Const ? slots[c].Default : null;
                switch (x.Name)
                {
                    case "op_Multiplication": if (One(vc)) return To(a); if (One(va)) return To(c); if (IntZero(vc)) return To(c); if (IntZero(va)) return To(a); break;
                    case "op_Division": if (One(vc)) return To(a); break;
                    case "op_Subtraction": if (PlusZero(vc) || IntZero(vc)) return To(a); break;
                    case "op_Addition": if (IntZero(vc)) return To(a); if (IntZero(va)) return To(c); break;
                    case "op_LeftShift": case "op_RightShift": if (IntZero(vc)) return To(a); break;
                    case "op_LogicalOr": case "op_LogicalXor": if (IntZero(vc)) return To(a); if (IntZero(va)) return To(c); break;
                    case "op_Equality": case "op_Inequality":
                        if (x.Module != "SystemBoolean") break; int other = vc is bool ? a : va is bool ? c : -1; if (other < 0) break; bool v = vc is bool q ? q : (bool)va;
                        if (v == (x.Name == "op_Equality")) return To(other);
                        return p.MakeExtern(ExternInfo.Get("SystemBoolean.__op_UnaryNegation__SystemBoolean__SystemBoolean"), new[] { other, o }, op.Origin);
                }
            }
            if (x.Signature == "SystemBoolean.__op_UnaryNegation__SystemBoolean__SystemBoolean")
            {
                int a = op.A[0]; Key key = default; Holder of = default; bool found = false;
                foreach (var kv in f.Done) if (kv.Value.Slot == a && (kv.Value.X.N == 3 || kv.Value.X.N == 2) && kv.Value.X.Ret == "SystemBoolean") { key = kv.Key; of = kv.Value; found = true; if (of.X == x || of.X.Opposite() != null) break; }
                if (!found) return null;
                if (of.X == x) return To(key.A);
                ExternInfo n = of.X.Opposite(); if (n == null || !Reads(n.Params[0], key.A) || !Reads(n.Params[1], key.B) || n.Fx > Fx.ReadWorld || n.Fx == Fx.ReadArray || n.Fx == Fx.PureThrows || n.N != 3) return null;
                return p.MakeExtern(n, new[] { key.A, key.B, o }, op.Origin);
            }
            return null;
        }
    }
}
