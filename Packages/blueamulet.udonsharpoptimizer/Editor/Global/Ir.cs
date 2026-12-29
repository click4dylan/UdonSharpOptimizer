using HarmonyLib;
using System;
using System.Collections.Generic;
using UdonSharp.Compiler.Assembly;
using UdonSharp.Compiler.Assembly.Instructions;
using UdonSharp.Compiler.Emit;
using UdonSharp.Compiler.Symbols;

namespace UdonSharpOptimizer.Global
{
    /// <summary>One variable on the program's heap.</summary>
    internal sealed class Slot
    {
        public int Id;
        public string Name;
        public Value Value;
        public string Type;          // Udon type name
        public Type System;
        public bool Const;           // never written
        public bool Shared;          // others can see it: fields and everything not known to be ours
        public bool Fixed;           // ours, but its name and its value at an entry belong to others: parameters and results of exported methods
        public bool Pinned;          // holds a value while other programs may run (or from one event to the next): what another activation would leave in it is kept
        public int Length = -2;      // an array that nobody replaces in this scene: how many elements; -1: it is null; -2: not known
        public bool Private => !Const && !Shared;
        public bool Free => !Const && !Shared && !Fixed && !Pinned;
        public object Default => Value.DefaultValue;
        public override string ToString() => Name;
    }

    internal enum OpKind : byte { Copy, Extern, Call }

    internal sealed class Op
    {
        public OpKind Kind;
        public int[] A;              // Copy: source, target. Extern: the arguments in order, the result last if X.HasOut
        public ExternInfo X;
        public Method Callee;
        public uint Origin;          // the address in the program as UdonSharp made it, for line numbers
        public uint Writes;          // Extern: arguments that may be written, the result not counted
        public bool HasOut => Kind == OpKind.Copy || Kind == OpKind.Extern && X.HasOut;
        public int Out => A[A.Length - 1];
        public int InCount => Kind == OpKind.Copy ? 1 : X.HasOut ? A.Length - 1 : A.Length;
        /// <summary>Its only effect is on its result and the arguments in Writes, and it cannot throw.</summary>
        public bool Quiet => Kind == OpKind.Copy || Kind == OpKind.Extern && X.Fx == Fx.Pure;
        public Op Clone() => new Op { Kind = Kind, A = A == null ? null : (int[])A.Clone(), X = X, Callee = Callee, Origin = Origin, Writes = Writes };
        public static Op Copy(int from, int to, uint origin) => new Op { Kind = OpKind.Copy, A = new[] { from, to }, Origin = origin };
    }

    internal enum TermKind : byte { None, Goto, Branch, Switch, Return, Exit }

    internal sealed class Block
    {
        public int Index;
        public int Uid;             // never changes and belongs to this block alone: its place in a BlockMap
        public readonly List<Op> Ops = new List<Op>();
        public readonly List<AssemblyInstruction> Tags = new List<AssemblyInstruction>(); // names by which others start the program here
        public bool PushExit;        // starts with the return address that ends the program
        public TermKind Term;
        public int Cond;             // Branch: the tested variable; Switch: the variable with the address
        public Block Next;           // Goto; Branch: if true
        public Block Else;           // Branch: if false
        public Block[] Table; public Value TableValue;
        public uint Origin;          // of the terminator
        public Method Method;
        // for the passes
        public int Preds, Mark; public Block Pred;
        public int Loop;             // nesting depth

        public IEnumerable<Block> Succ()
        {
            if (Term == TermKind.Goto) yield return Next;
            else if (Term == TermKind.Branch) { yield return Next; yield return Else; }
            else if (Term == TermKind.Switch) foreach (Block b in Table) yield return b;
        }
        public void Retarget(Block from, Block to)
        {
            if ((Term == TermKind.Goto || Term == TermKind.Branch) && Next == from) Next = to;
            if (Term == TermKind.Branch && Else == from) Else = to;
            if (Term == TermKind.Switch) for (int k = 0; k < Table.Length; k++) if (Table[k] == from) Table[k] = to;
        }
        public override string ToString() => "B" + Index;
    }

    internal sealed class Method
    {
        public int Index;
        public Block Entry;                              // where calls go
        public readonly List<Block> Exports = new List<Block>(); // where others start it
        public List<Block> Blocks = new List<Block>();
        public int Result = -1;
        public int[] Parameters = Array.Empty<int>();
        public string Name;
        public bool Exported => Exports.Count > 0;
        // summary of everything it may do, calls included
        public ulong[] Written; public bool Clock, Barrier, WritesArrays, WritesWorld, Recursive; public int Calls;
    }

    internal sealed class Program
    {
        public readonly OptimizerContext Context;
        public readonly List<Slot> Slots = new List<Slot>();
        public readonly Dictionary<string, int> ByName = new Dictionary<string, int>();
        public List<Method> Methods = new List<Method>();
        public readonly List<Value> ReturnAddresses = new List<Value>();
        public Value ReturnJump, ExitAddress;
        public int Words => (Slots.Count + 63) >> 6;
        public int BlockCount => _blocks;
        private int _blocks;
        private readonly Dictionary<string, int> _consts = new Dictionary<string, int>();
        public static readonly AccessTools.FieldRef<object, Dictionary<MethodSymbol, EmitContext.MethodLinkage>> Linkages = AccessTools.FieldRefAccess<Dictionary<MethodSymbol, EmitContext.MethodLinkage>>(typeof(EmitContext), "_linkages");

        public Program(OptimizerContext context) { Context = context; }

        /// <summary>For the report: what was done where, and about how many ns of the client that saves each time.</summary>
        public void Note(Kind kind, uint origin, float saved, string about = null) => Context.Notes.Add(new Note { Kind = kind, Origin = origin, Saved = saved, About = about });

        public Block NewBlock(Method m) { var b = new Block { Index = _blocks, Uid = _blocks++, Method = m }; m?.Blocks.Add(b); return b; }

        public int SlotOf(Value v)
        {
            if (ByName.TryGetValue(v.UniqueID, out int id)) return id;
            var s = new Slot { Id = Slots.Count, Name = v.UniqueID, Value = v, Type = v.UdonType.ExternSignature, System = v.UdonType.SystemType };
            Value.ValueFlags f = v.Flags;
            if ((f & (Value.ValueFlags.Constant | Value.ValueFlags.UdonThis)) != 0) s.Const = true;
            else if (v.DefaultValue is uint[] && v.UniqueID.StartsWith("__gintnl_SwitchTable_", StringComparison.Ordinal)) s.Const = true;
            else if ((f & Value.ValueFlags.Internal) != 0 || (f & Value.ValueFlags.Local) != 0) { }
            else s.Shared = true;
            Slots.Add(s); ByName.Add(s.Name, s.Id);
            if (s.Const)
            {
                string key = (f & Value.ValueFlags.UdonThis) != 0 ? "this:" + s.Type : ConstKey(s.Type, v.DefaultValue);
                if (key != null) { if (_consts.TryGetValue(key, out int first)) { ByName[s.Name] = first; return first; } _consts[key] = s.Id; }
            }
            return s.Id;
        }

        private static string ConstKey(string type, object v)
        {
            if (v == null) return type + ":null";
            switch (v)
            {
                case float f: return type + ":" + BitConverter.ToInt32(BitConverter.GetBytes(f), 0);
                case double d: return type + ":" + BitConverter.DoubleToInt64Bits(d);
                case bool _: case int _: case uint _: case long _: case ulong _: case short _: case ushort _: case byte _: case sbyte _: case char _: return type + ":" + Convert.ToString(v, System.Globalization.CultureInfo.InvariantCulture);
                case string s: return type + ":" + s;
                case UnityEngine.Vector3 a: return type + ":" + ConstKey("", a.x) + ConstKey("", a.y) + ConstKey("", a.z);
                case UnityEngine.Vector2 a: return type + ":" + ConstKey("", a.x) + ConstKey("", a.y);
                case UnityEngine.Vector4 a: return type + ":" + ConstKey("", a.x) + ConstKey("", a.y) + ConstKey("", a.z) + ConstKey("", a.w);
                case UnityEngine.Quaternion a: return type + ":" + ConstKey("", a.x) + ConstKey("", a.y) + ConstKey("", a.z) + ConstKey("", a.w);
                case UnityEngine.Color a: return type + ":" + ConstKey("", a.r) + ConstKey("", a.g) + ConstKey("", a.b) + ConstKey("", a.a);
                default: return null;
            }
        }

        /// <summary>A constant of the type of an existing slot. Not by ValueTable.GetConstantValue: that takes -0 for 0.</summary>
        public int Constant(TypeSymbol type, object value)
        {
            string udon = type.UdonType.ExternSignature, key = ConstKey(udon, value);
            if (key == null) return -1;
            if (_consts.TryGetValue(key, out int id)) return id;
            string name; int n = _consts.Count; do name = "__const_opt_" + udon + "_" + n++; while (ByName.ContainsKey(name));
            var v = new Value(Context.AssemblyModule.RootTable, name, type, Value.ValueFlags.Constant) { DefaultValue = value };
            Context.AssemblyModule.RootTable.Values.Add(v);
            return SlotOf(v);
        }

        public int NewSlot(int like, string what)
        {
            Slot s = Slots[like]; string name; int n = Slots.Count; do name = "__" + what + "_" + s.Type + "_" + n++; while (ByName.ContainsKey(name));
            var v = new Value(Context.AssemblyModule.RootTable, name, s.Value.UserType, Value.ValueFlags.Internal);
            Context.AssemblyModule.RootTable.Values.Add(v);
            return SlotOf(v);
        }

        public IEnumerable<Block> AllBlocks() { foreach (Method m in Methods) foreach (Block b in m.Blocks) yield return b; }

        // ------------------------------------------------------------------ from UdonSharp's instructions

        public static Program Build(OptimizerContext context)
        {
            var p = new Program(context);
            List<AssemblyInstruction> code = context.Instrs;
            var links = new Dictionary<uint, EmitContext.MethodLinkage>(); var names = new Dictionary<uint, string>();
            foreach (var kv in Linkages(context.ModuleEmitContext)) if (kv.Value.MethodLabel.Address != uint.MaxValue) { links[kv.Value.MethodLabel.Address] = kv.Value; names[kv.Value.MethodLabel.Address] = kv.Key.Name; }

            var leaders = new HashSet<uint>(links.Keys);
            foreach (JumpLabel l in context.JumpLabels) leaders.Add(l.Address);
            foreach (Value t in context.SwitchTables) foreach (uint a in (uint[])t.DefaultValue) leaders.Add(a);

            var at = new Dictionary<uint, Block>();
            var jumps = new List<(Block b, uint next, uint other)>(); var tables = new List<(Block b, uint[] targets)>(); var calls = new List<(Op op, uint to)>();
            var pending = new List<Value>();
            Block cur = null; bool open = false;
            var all = new List<Block>();
            Block Start(uint address)
            {
                Block b = new Block { Index = p._blocks, Uid = p._blocks++ }; all.Add(b);
                if (open) { cur.Term = TermKind.Goto; cur.Next = b; cur.Origin = address; }
                cur = b; open = true; return b;
            }

            for (int i = 0; i < code.Count; i++)
            {
                AssemblyInstruction ins = code[i]; uint adr = ins.InstructionAddress;
                if (ins is Comment || ins is SyncTag) continue;
                if (ins is ExportTag || ins is FieldCallbackExportTag) { Start(adr).Tags.Add(ins); continue; }
                bool pushExit = ins is PushInstruction pe && IsExit(pe.PushValue) && i + 1 < code.Count && code[i + 1] is Comment note && note.Comment == "";
                if (leaders.Contains(adr) && !at.ContainsKey(adr) && !pushExit) at[adr] = Start(adr);
                else if (!open) Start(adr);
                if (pushExit)
                {
                    if (cur.Ops.Count > 0) Start(adr);
                    cur.PushExit = true; p.ExitAddress = ((PushInstruction)ins).PushValue; continue;
                }
                switch (ins)
                {
                    case NopInstruction _: break;
                    case PushInstruction x: pending.Add(x.PushValue); break;
                    case CopyInstruction c: cur.Ops.Add(Op.Copy(p.SlotOf(c.SourceValue), p.SlotOf(c.TargetValue), adr)); break;
                    case ExternInstruction x: p.AddExtern(cur, x.Extern.ExternSignature, pending, adr); break;
                    case ExternGetInstruction x: p.AddExtern(cur, x.Extern.ExternGetSignature, pending, adr); break;
                    case ExternSetInstruction x: p.AddExtern(cur, x.Extern.ExternSetSignature, pending, adr); break;
                    case JumpInstruction j:
                        if (pending.Count > 0 && IsReturnAddress(pending[pending.Count - 1]) && (uint)pending[pending.Count - 1].DefaultValue == adr + ins.Size && links.ContainsKey(j.JumpTarget.Address))
                        {
                            p.ReturnAddresses.Add(pending[pending.Count - 1]); pending.RemoveAt(pending.Count - 1);
                            var op = new Op { Kind = OpKind.Call, A = Array.Empty<int>(), Origin = adr }; cur.Ops.Add(op); calls.Add((op, j.JumpTarget.Address));
                        }
                        else { cur.Term = TermKind.Goto; cur.Origin = adr; jumps.Add((cur, j.JumpTarget.Address, uint.MaxValue)); open = false; }
                        break;
                    case JumpIfFalseInstruction f:
                    {
                        cur.Term = TermKind.Branch; cur.Origin = adr; cur.Cond = p.SlotOf(f.ConditionValue); Block b = cur; jumps.Add((b, uint.MaxValue, f.JumpTarget.Address));
                        open = false; uint next = adr + ins.Size; Block n = Start(next); if (leaders.Contains(next)) at[next] = n; b.Next = n;
                        break;
                    }
                    case JumpIndirectInstruction ji:
                    {
                        Op last = cur.Ops.Count > 0 ? cur.Ops[cur.Ops.Count - 1] : null;
                        if (last == null || last.Kind != OpKind.Extern || last.X.Signature != "SystemUInt32Array.__Get__SystemInt32__SystemUInt32" || last.Out != p.SlotOf(ji.JumpTargetValue) || !(p.Slots[last.A[0]].Default is uint[] targets)) throw new OptimizerAbortException("a jump to an unknown address");
                        cur.Term = TermKind.Switch; cur.Origin = adr; cur.Cond = last.Out; cur.TableValue = p.Slots[last.A[0]].Value; tables.Add((cur, targets)); open = false;
                        break;
                    }
                    case RetInstruction r:
                        if (pending.Count != 0) throw new OptimizerAbortException("values left on the stack at a return");
                        p.ReturnJump = r.RetValRef; cur.Term = TermKind.Return; cur.Origin = adr; open = false; break;
                    default: throw new OptimizerAbortException("an instruction not known: " + ins);
                }
                // What is pushed are places, not values: a push may wait for the extern that takes it, over jumps as well
            }
            if (open) throw new OptimizerAbortException("the program runs over its end");
            Block To(uint a) => at.TryGetValue(a, out Block b) ? b : throw new OptimizerAbortException($"jump to nowhere {a:X4}");
            foreach (var j in jumps) { if (j.next != uint.MaxValue) j.b.Next = To(j.next); if (j.other != uint.MaxValue) j.b.Else = To(j.other); }
            foreach (var t in tables) { t.b.Table = new Block[t.targets.Length]; for (int k = 0; k < t.targets.Length; k++) t.b.Table[k] = To(t.targets[k]); }

            // methods
            var byEntry = new Dictionary<Block, Method>();
            foreach (var kv in links)
            {
                if (!at.TryGetValue(kv.Key, out Block entry)) continue;
                var m = new Method { Index = p.Methods.Count, Entry = entry, Name = names[kv.Key] };
                if (kv.Value.ReturnValue != null) m.Result = p.SlotOf(kv.Value.ReturnValue);
                m.Parameters = Array.ConvertAll(kv.Value.ParameterValues, v => p.SlotOf(v));
                p.Methods.Add(m); byEntry[entry] = m;
            }
            foreach (var c in calls) c.op.Callee = byEntry[To(c.to)];
            foreach (Method m in p.Methods) p.Claim(m, m.Entry);
            foreach (Block b in all)
            {
                if (b.Tags.Count == 0) continue;
                if (b.Method != null) { if (!b.Method.Exports.Contains(b)) b.Method.Exports.Add(b); continue; } // on the way of an entry before it
                Block e = b; while (e.Method == null) { if (e.Term != TermKind.Goto) throw new OptimizerAbortException("an entry that is no method"); e = e.Next; }
                Method m = e.Method; if (e != m.Entry) throw new OptimizerAbortException("an entry into the middle of a method");
                m.Exports.Add(b); for (e = b; e.Method == null; e = e.Next) { e.Method = m; m.Blocks.Add(e); }
            }
            // parameters and results of methods that nobody else can start are ours
            var foreign = new HashSet<int>();
            foreach (Method m in p.Methods) if (m.Exported) { foreach (int s in m.Parameters) foreign.Add(s); if (m.Result >= 0) foreign.Add(m.Result); }
            foreach (Method m in p.Methods) { foreach (int s in m.Parameters) p.Own(s, foreign); if (m.Result >= 0) p.Own(m.Result, foreign); }
            return p;
        }

        private void Own(int s, HashSet<int> foreign)
        {
            Slot x = Slots[s]; if (x.Const || (x.Value.Flags & Value.ValueFlags.Parameter) == 0) return;
            x.Shared = false; x.Fixed = foreign.Contains(s);
        }

        private void Claim(Method m, Block from)
        {
            var todo = new Stack<Block>(); todo.Push(from);
            while (todo.Count > 0)
            {
                Block b = todo.Pop(); if (b.Method == m) continue; if (b.Method != null) throw new OptimizerAbortException("two methods share code");
                b.Method = m; m.Blocks.Add(b); foreach (Block s in b.Succ()) todo.Push(s);
            }
            m.Blocks.Sort((a, b) => a.Index.CompareTo(b.Index));
        }

        internal static bool IsReturnAddress(Value v) => v.Flags == Value.ValueFlags.InternalGlobal && v.DefaultValue is uint && v.UniqueID.StartsWith("__gintnl_RetAddress_", StringComparison.Ordinal);
        private static bool IsExit(Value v) => (v.Flags & Value.ValueFlags.Constant) != 0 && v.DefaultValue is uint u && u == 0xFFFFFFFF;

        private void AddExtern(Block b, string signature, List<Value> pending, uint adr)
        {
            ExternInfo x = ExternInfo.Get(signature);
            if (pending.Count < x.N) throw new OptimizerAbortException("too few values for " + signature);
            var a = new int[x.N]; int from = pending.Count - x.N;
            for (int k = 0; k < x.N; k++) { if (IsReturnAddress(pending[from + k])) throw new OptimizerAbortException("a return address given to " + signature); a[k] = SlotOf(pending[from + k]); }
            pending.RemoveRange(from, x.N);
            b.Ops.Add(MakeExtern(x, a, adr));
        }

        public Op MakeExtern(ExternInfo x, int[] a, uint origin)
        {
            uint w = x.Writes;
            if (x.WritesInstanceIfStruct && a.Length > 0 && Slots[a[0]].System != null && Slots[a[0]].System.IsValueType) w |= 1;
            return new Op { Kind = OpKind.Extern, X = x, A = a, Origin = origin, Writes = w };
        }
    }
}
