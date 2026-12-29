using System;
using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    /// <summary>What is certain about the fields of one program in one scene: nothing writes them, and they start with the same value in every behaviour that runs the program.</summary>
    internal sealed class Facts
    {
        /// <summary>Numbers, bools, texts and vectors that can be built into the code.</summary>
        public readonly Dictionary<string, object> Values = new Dictionary<string, object>(StringComparer.Ordinal);
        /// <summary>Arrays: how many elements; -1 where the field is null.</summary>
        public readonly Dictionary<string, int> Lengths = new Dictionary<string, int>(StringComparer.Ordinal);
        public int Count => Values.Count + Lengths.Count;

        /// <summary>Puts them into a program that has just been read from UdonSharp's code. Whatever does not fit exactly is left alone.</summary>
        public int Apply(Program p)
        {
            int n = 0; var built = new Dictionary<int, int>();
            foreach (Slot s in p.Slots.ToArray())
            {
                if (!s.Shared || s.Const) continue;
                if (Lengths.TryGetValue(s.Name, out int length) && s.System != null && s.System.IsArray) { s.Length = length; n++; }
                if (Values.TryGetValue(s.Name, out object v) && v != null && s.System == v.GetType()) { int c = p.Constant(s.Value.UserType, v); if (c >= 0) { built[s.Id] = c; n++; } }
            }
            if (built.Count == 0) return n;
            foreach (Block b in p.AllBlocks())
            {
                foreach (Op op in b.Ops)
                {
                    if (op.Kind == OpKind.Call) continue; int[] a = null;
                    for (int k = 0; k < op.InCount; k++)
                        if (built.TryGetValue(op.A[k], out int c) && (op.Writes >> k & 1) == 0) { a = a ?? (int[])op.A.Clone(); a[k] = c; p.Note(Kind.Setting, op.Origin, 0, p.Slots[op.A[k]].Name); }
                    if (a != null) op.A = a;
                }
                if (b.Term == TermKind.Branch && built.TryGetValue(b.Cond, out int t)) { p.Note(Kind.Setting, b.Origin, 0, p.Slots[b.Cond].Name); b.Cond = t; }
            }
            return n;
        }

        /// <summary>For the key of the cache.</summary>
        public string Text()
        {
            var o = new List<string>(); foreach (var kv in Lengths) o.Add("length " + kv.Key + " " + kv.Value); foreach (var kv in Values) o.Add("value " + kv.Key + " " + Show(kv.Value)); o.Sort(StringComparer.Ordinal); return string.Join("\n", o);
        }
        internal static string Show(object v)
        {
            string F(float f) => BitConverter.ToInt32(BitConverter.GetBytes(f), 0).ToString("X8");
            switch (v)
            {
                case float f: return "float " + F(f); case double d: return "double " + BitConverter.DoubleToInt64Bits(d).ToString("X16"); case UnityEngine.Vector2 a: return "v2 " + F(a.x) + F(a.y); case UnityEngine.Vector3 a: return "v3 " + F(a.x) + F(a.y) + F(a.z);
                case UnityEngine.Vector4 a: return "v4 " + F(a.x) + F(a.y) + F(a.z) + F(a.w); case UnityEngine.Quaternion a: return "q " + F(a.x) + F(a.y) + F(a.z) + F(a.w); case UnityEngine.Color a: return "c " + F(a.r) + F(a.g) + F(a.b) + F(a.a);
                case string s: return "string " + s.Length + ":" + s; default: return v.GetType().Name + " " + Convert.ToString(v, System.Globalization.CultureInfo.InvariantCulture);
            }
        }
        /// <summary>Kinds of values that Program.Constant can hold bit for bit.</summary>
        internal static bool Plain(object v) => v is bool || v is int || v is uint || v is long || v is ulong || v is short || v is ushort || v is byte || v is sbyte || v is char || v is float || v is double || v is string || v is UnityEngine.Vector2 || v is UnityEngine.Vector3 || v is UnityEngine.Vector4 || v is UnityEngine.Quaternion || v is UnityEngine.Color;
    }

    /// <summary>
    /// The whole scene as one: every program in it, with the values each behaviour starts with. Finds the fields that nobody writes: not their own program, and no other one by name
    /// (SetProgramVariable). A name that is not written in the code is followed to where it comes from: constants, fields that hold the same text for good, arrays of texts set in the editor.
    /// If one of them cannot be followed, any field may be written, and nothing at all is taken as certain.
    /// </summary>
    internal sealed class SceneFacts
    {
        internal sealed class Member
        {
            public string Name; public Program Code;
            /// <summary>One for each behaviour: the values its fields start with. Null for a field that the behaviour does not know.</summary>
            public readonly List<Func<string, object>> Behaviours = new List<Func<string, object>>();
            public readonly HashSet<string> Synced = new HashSet<string>(StringComparer.Ordinal), FromNet = new HashSet<string>(StringComparer.Ordinal);
            // worked out here
            public readonly Dictionary<int, List<(Op op, int arg)>> Writers = new Dictionary<int, List<(Op, int)>>(), Uses = new Dictionary<int, List<(Op, int)>>();
            public readonly HashSet<string> OwnWrites = new HashSet<string>(StringComparer.Ordinal);
            public string Where(uint origin) => Name + (At == null ? "" : " " + At(origin)); public Func<uint, string> At;
        }

        /// <summary>A set of names: exact ones, beginnings, or any at all.</summary>
        private sealed class Names
        {
            public string Any; public readonly HashSet<string> Exact = new HashSet<string>(StringComparer.Ordinal), Start = new HashSet<string>(StringComparer.Ordinal);
            public bool Has(string n) { if (Any != null || Exact.Contains(n)) return true; foreach (string s in Start) if (n.StartsWith(s, StringComparison.Ordinal)) return true; return false; }
            public int Size => Exact.Count + Start.Count + (Any != null ? 1 << 20 : 0);
        }

        private readonly List<Member> members; private Names written = new Names(), read = new Names();
        /// <summary>Who writes a name from outside, for the report.</summary>
        public readonly Dictionary<string, string> WrittenBy = new Dictionary<string, string>(StringComparer.Ordinal);
        /// <summary>Why nothing is certain; null if all could be followed.</summary>
        public string Open;
        /// <summary>For the report: program, field, why not.</summary>
        public readonly List<(string program, string field, string why)> Refused = new List<(string, string, string)>();

        internal const string Receiver = "VRCUdonCommonInterfacesIUdonEventReceiver";
        /// <summary>Calls that take a behaviour and a text, and only run an event of that name.</summary>
        internal static readonly HashSet<string> JustCalls = new HashSet<string> { "SendCustomNetworkEvent", "GetQueuedEvents", "DelayedCall", "OnComplete", "OnRewind" };

        public SceneFacts(List<Member> members, string open)
        {
            this.members = members; Open = open; if (open != null) return;
            foreach (Member m in members) Look(m);
            // which names are written and read depends on fields that may themselves be written by name: larger until nothing is added
            for (int round = 0; round < 40; round++)
            {
                int before = written.Size + read.Size; Names w = new Names(), r = new Names();
                foreach (Member m in members)
                    foreach (Block b in m.Code.AllBlocks()) foreach (Op op in b.Ops)
                    {
                        if (op.Kind != OpKind.Extern) continue; string call = op.X.Name;
                        if (Array.IndexOf(op.X.Params, Receiver) >= 0 && !JustCalls.Contains(call))
                        {
                            // VRCTween.TweenFloat(from, to, seconds, behaviour, "variable", "event" ...) writes a variable by its name for as long as it runs, and a later SDK may have more of that kind: every text given to such a call counts as a name that is written
                            for (int k = 0; k < op.X.Params.Length; k++)
                            {
                                if (op.X.Params[k] != "SystemString") { if (op.X.Params[k] == "SystemStringArray" || op.X.Params[k] == "SystemObject" || op.X.Params[k] == "SystemObjectArray") Give(w, m.Where(op.Origin) + ": " + op.X.Signature); continue; }
                                var name = new Names(); Trace(m, op.A[k + (op.X.Instance ? 1 : 0)], name, new HashSet<(Member, int)>()); if (name.Any != null) name.Any = m.Where(op.Origin) + ": " + name.Any; foreach (string n in name.Exact) if (!WrittenBy.ContainsKey(n)) WrittenBy[n] = m.Where(op.Origin); Join(w, name);
                            }
                            continue;
                        }
                        if (!call.Contains("ProgramVariable") || call == "GetProgramVariableType") continue;
                        bool set = call == "SetProgramVariable"; if (!set && call != "GetProgramVariable" && call != "TryGetProgramVariable" || !op.X.Instance || op.A.Length < 2) { Give(w, "a call that is not known: " + op.X.Signature); continue; }
                        var one = new Names(); Trace(m, op.A[1], one, new HashSet<(Member, int)>()); if (one.Any != null) one.Any = m.Where(op.Origin) + ": " + one.Any;
                        if (set) foreach (string n in one.Exact) if (!WrittenBy.ContainsKey(n)) WrittenBy[n] = m.Where(op.Origin); Join(set ? w : r, one);
                    }
                Join(w, written); Join(r, read); written = w; read = r; if (written.Size + read.Size == before && round > 0) { if (written.Any != null) Open = written.Any; return; }
            }
            Open = "the names written by SetProgramVariable did not settle";
        }
        private static void Give(Names n, string any) { if (n.Any == null) n.Any = any; }
        private static void Join(Names to, Names from) { if (from.Any != null) Give(to, from.Any); to.Exact.UnionWith(from.Exact); to.Start.UnionWith(from.Start); }

        private static void Look(Member m)
        {
            void Add(Dictionary<int, List<(Op, int)>> d, int s, Op op, int k) { if (!d.TryGetValue(s, out var l)) d[s] = l = new List<(Op, int)>(); l.Add((op, k)); }
            foreach (Block b in m.Code.AllBlocks()) foreach (Op op in b.Ops)
            {
                if (op.Kind == OpKind.Call) continue;
                for (int k = 0; k < op.A.Length; k++)
                {
                    bool result = op.HasOut && k == op.A.Length - 1, writes = result || op.Kind == OpKind.Extern && (op.Writes >> k & 1) != 0;
                    if (writes) { Add(m.Writers, op.A[k], op, k); if (!m.Code.Slots[op.A[k]].Const) m.OwnWrites.Add(m.Code.Slots[op.A[k]].Name); }
                    if (!result) Add(m.Uses, op.A[k], op, k);
                }
            }
        }

        /// <summary>Which texts a variable can hold.</summary>
        private void Trace(Member m, int slot, Names into, HashSet<(Member, int)> seen)
        {
            if (into.Any != null || !seen.Add((m, slot))) return; Slot s = m.Code.Slots[slot];
            if (s.Const) { if (s.Default is string t) into.Exact.Add(t); else if (s.Default != null || (s.Value.Flags & UdonSharp.Compiler.Emit.Value.ValueFlags.UdonThis) != 0) Give(into, "a name that is no text"); return; }
            if (Outside(m, s, out string why)) { Give(into, why); return; }
            if (s.Shared) foreach (var of in m.Behaviours) { object v = of(s.Name); if (v is string t) into.Exact.Add(t); else if (v != null) { Give(into, "the field " + s.Name + " holds no text"); return; } }
            if (!m.Writers.TryGetValue(slot, out var writers)) return;
            foreach (var w in writers)
            {
                Op op = w.op; if (op.Kind == OpKind.Copy) { Trace(m, op.A[0], into, seen); continue; }
                if (w.arg == op.A.Length - 1 && op.HasOut)
                {
                    if (op.X.Signature == "SystemStringArray.__Get__SystemInt32__SystemString") { Texts(m, op.A[0], into); continue; }
                    if (op.X.Signature == "SystemObjectArray.__Get__SystemInt32__SystemObject")
                    {
                        // out of the recursion stack: what the variable held before (Restores)
                        string no = Restores.Prove(m, op.A[0], n => written.Has(n) || read.Has(n));
                        if (no == null) continue; Give(into, "a name made by " + op.X.Signature + " (" + no + ")"); return;
                    }
                    if (op.X.Module == "SystemString" && (op.X.Name == "Concat" || op.X.Name == "op_Addition") && op.X.Params.Length >= 2 && m.Code.Slots[op.A[0]].Const && m.Code.Slots[op.A[0]].Default is string start && start.Length > 0) { into.Start.Add(start); continue; }
                }
                Give(into, "a name made by " + op.X.Signature); return;
            }
        }

        // may somebody else than the program itself, and the editor before the start, have put something into it?
        private bool Outside(Member m, Slot s, out string why)
        {
            why = null; if (!s.Shared && !s.Fixed) return false;
            if (m.Synced.Contains(s.Name)) why = "the synced field " + s.Name; else if (m.FromNet.Contains(s.Name)) why = s.Name + ", which comes over the network";
            else if ((s.Value.Flags & UdonSharp.Compiler.Emit.Value.ValueFlags.BuiltinVar) != 0) why = s.Name + ", which VRChat sets";
            else if (s.Fixed && !s.Name.EndsWith("__param", StringComparison.Ordinal) && !s.Name.EndsWith("__ret", StringComparison.Ordinal)) why = s.Name + ", which comes with an event of VRChat"; else if (written.Has(s.Name)) why = s.Name + ", which another program writes";
            return why != null;
        }

        /// <summary>The texts in an array that is set in the editor and whose elements nobody can change.</summary>
        private void Texts(Member m, int slot, Names into)
        {
            Slot s = m.Code.Slots[slot];
            if (!s.Shared || s.Const) { Give(into, "a name out of an array that is made while the world runs"); return; }
            if (Outside(m, s, out string why)) { Give(into, why); return; }
            if (m.OwnWrites.Contains(s.Name)) { Give(into, "a name out of " + s.Name + ", which the program sets itself"); return; }
            if (read.Has(s.Name)) { Give(into, "a name out of " + s.Name + ", which other programs can get hold of"); return; }
            if (m.Uses.TryGetValue(slot, out var uses)) foreach (var u in uses)
                if (u.op.Kind != OpKind.Extern || u.arg != 0 && !Compared(u.op) || !(u.op.X.Name == "Get" || u.op.X.Name == "get_Length" || Compared(u.op))) { Give(into, "a name out of " + s.Name + ", which is handed on"); return; }
            foreach (var of in m.Behaviours) { object v = of(s.Name); if (v == null) continue; if (!(v is string[] a)) { Give(into, "the field " + s.Name + " holds no texts"); return; } foreach (string t in a) if (t != null) into.Exact.Add(t); }
        }
        private static bool Compared(Op op) => op.X.Module == "SystemObject" && (op.X.Name == "op_Equality" || op.X.Name == "op_Inequality");

        /// <summary>What is certain for one program. Programs that no behaviour runs get nothing.</summary>
        public Facts Of(Member m)
        {
            var f = new Facts(); if (Open != null || m.Behaviours.Count == 0) return f;
            foreach (Slot s in m.Code.Slots)
            {
                if (!s.Shared || s.Const || s.System == null || !m.Uses.ContainsKey(s.Id) && !Tested(m, s.Id) || (s.Value.Flags & UdonSharp.Compiler.Emit.Value.ValueFlags.Field) == 0) continue;
                bool array = s.System.IsArray, plain = s.System.IsPrimitive || s.System == typeof(string) || s.System == typeof(UnityEngine.Vector2) || s.System == typeof(UnityEngine.Vector3) || s.System == typeof(UnityEngine.Vector4) || s.System == typeof(UnityEngine.Quaternion) || s.System == typeof(UnityEngine.Color);
                if (!array && !plain || m.OwnWrites.Contains(s.Name)) continue;
                if (Outside(m, s, out _)) { Refused.Add((m.Name, s.Name, m.Synced.Contains(s.Name) ? "it is synced" : "written by name from " + (WrittenBy.TryGetValue(s.Name, out string by) ? by : "another program"))); continue; }
                bool same = true, first = true; object value = null; int length = 0;
                foreach (var of in m.Behaviours)
                {
                    object v = of(s.Name);
                    if (array) { int n = v == null ? -1 : v is Array a && s.System.IsInstanceOfType(v) ? a.Length : -2; if (n == -2 || !first && n != length) { same = false; break; } length = n; }
                    else { if (v == null || v.GetType() != s.System || !Facts.Plain(v) || !first && Facts.Show(v) != Facts.Show(value)) { same = false; break; } value = v; }
                    first = false;
                }
                if (!same) { Refused.Add((m.Name, s.Name, "not the same in all " + m.Behaviours.Count + " behaviours")); continue; }
                if (array) f.Lengths[s.Name] = length; else f.Values[s.Name] = value;
            }
            return f;
        }
        private static bool Tested(Member m, int slot) { foreach (Block b in m.Code.AllBlocks()) if (b.Term == TermKind.Branch && b.Cond == slot) return true; return false; }
    }
}
