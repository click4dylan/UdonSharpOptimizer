using HarmonyLib;
using System;
using System.Collections.Generic;
using UdonSharp.Compiler;
using UdonSharp.Compiler.Assembly;
using UdonSharp.Compiler.Assembly.Instructions;
using UdonSharp.Compiler.Emit;
using UdonSharp.Compiler.Symbols;

namespace UdonSharpOptimizer.Global
{
    /// <summary>Lays the blocks out and writes instructions, addresses, tables and line numbers back into the module.</summary>
    internal sealed class Emitter
    {
        private sealed class Named : IExternSymbol { public string ExternSignature { get; set; } }

        private static readonly AccessTools.FieldRef<object, List<AssemblyInstruction>> Instructions = AccessTools.FieldRefAccess<List<AssemblyInstruction>>(typeof(AssemblyModule), "_instructions");
        private static readonly AccessTools.FieldRef<object, List<MethodDebugInfo>> DebugInfos = AccessTools.FieldRefAccess<List<MethodDebugInfo>>(typeof(AssemblyDebugInfo), "_methodDebugInfos");

        private readonly Program p; private readonly OptimizerSettings set; private Liveness live;
        private readonly Dictionary<Block, JumpLabel> labels = new Dictionary<Block, JumpLabel>();
        private readonly List<(AssemblyInstruction ins, uint origin)> code = new List<(AssemblyInstruction, uint)>();
        private readonly List<(Value value, int after)> returns = new List<(Value, int)>(); private int usedReturns;
        private readonly List<(Value table, Block[] targets)> tables = new List<(Value, Block[])>();
        private int infinity = -1;
        private readonly JumpLabel theEnd = new JumpLabel { Address = 0xFFFFFFFC };

        public Emitter(Program p, OptimizerSettings set) { this.p = p; this.set = set; }

        private JumpLabel Label(Block b) { if (!labels.TryGetValue(b, out JumpLabel l)) labels[b] = l = new JumpLabel(); return l; }
        private void Add(AssemblyInstruction i, uint origin) => code.Add((i, origin));
        private void Push(int slot, uint origin) => Add(new PushInstruction(p.Slots[slot].Value), origin);

        // ------------------------------------------------------------------ order

        private bool Turnable(Block b)
        {
            if (b.Term != TermKind.Branch || b.Ops.Count == 0) return false; Op op = b.Ops[b.Ops.Count - 1];
            if (op.Kind != OpKind.Extern || !op.HasOut || op.Out != b.Cond || !p.Slots[b.Cond].Free || op.X.Opposite() == null) return false;
            for (int k = 0; k < op.InCount; k++) if (op.A[k] == b.Cond) return false;
            foreach (Block s in b.Succ()) if (Bits.Has(live.In[s], b.Cond)) return false;
            return true;
        }
        private void Turn(Block b) { Op op = b.Ops[b.Ops.Count - 1]; Op n = op.Clone(); n.X = op.X.Opposite(); b.Ops[b.Ops.Count - 1] = n; Block t = b.Next; b.Next = b.Else; b.Else = t; }

        private List<Block> Order(Method m)
        {
            var order = new List<Block>(); var placed = new HashSet<Block>(); var later = new Stack<Block>(); var heads = new Dictionary<Block, LoopInfo>();
            if (set.GlobalLayout)
                foreach (LoopInfo l in LoopFinder.Find(m))
                    if (l.Head != m.Entry && l.Head.Tags.Count == 0 && Turnable(l.Head) && l.Body.Contains(l.Head.Next) && l.Head.Next != l.Head && !l.Body.Contains(l.Head.Else)) heads[l.Head] = l;
            later.Push(m.Entry); for (int i = m.Exports.Count - 1; i >= 0; i--) later.Push(m.Exports[i]);
            while (later.Count > 0)
            {
                Block b = later.Pop();
                while (b != null && placed.Add(b))
                {
                    order.Add(b); Block next = null;
                    if (b.Term == TermKind.Goto)
                    {
                        next = b.Next;
                        // a loop with its test at the end: one jump a turn less
                        if (!placed.Contains(next) && heads.TryGetValue(next, out LoopInfo l) && !l.Body.Contains(b) && !placed.Contains(next.Next)) { later.Push(next); next = next.Next; }
                    }
                    else if (b.Term == TermKind.Branch)
                    {
                        if (heads.TryGetValue(b, out LoopInfo l) && placed.Contains(b.Next) && !placed.Contains(b.Else)) next = b.Else;
                        else { next = b.Next; if (placed.Contains(next)) next = b.Else; else later.Push(b.Else); }
                    }
                    else if (b.Term == TermKind.Switch) { for (int k = b.Table.Length - 1; k >= 0; k--) later.Push(b.Table[k]); }
                    b = next != null && !placed.Contains(next) ? next : null;
                }
            }
            return order;
        }

        // ------------------------------------------------------------------ instructions

        private Value ReturnAddress()
        {
            if (usedReturns < p.ReturnAddresses.Count) return p.ReturnAddresses[usedReturns++];
            Value v = p.Context.AssemblyModule.RootTable.CreateGlobalInternalValue(p.ReturnJump.UserType, "RetAddress"); p.ReturnAddresses.Add(v); usedReturns++; return v;
        }

        private static readonly System.Collections.Concurrent.ConcurrentDictionary<string, Named> Names = new System.Collections.Concurrent.ConcurrentDictionary<string, Named>();

        public void Run()
        {
            live = new Liveness(p); uint before = p.Context.AssemblyModule.CurrentAddress;
            var starts = new Dictionary<int, List<Block>>();
            foreach (Method m in p.Methods)
            {
                List<Block> order = Order(m);
                Add(new Comment(""), m.Entry.Origin); Add(new Comment(m.Name ?? "?"), m.Entry.Origin); Add(new Comment(""), m.Entry.Origin);
                for (int n = 0; n < order.Count; n++)
                {
                    Block b = order[n], next = n + 1 < order.Count ? order[n + 1] : null;
                    if (!starts.TryGetValue(code.Count, out List<Block> here)) starts[code.Count] = here = new List<Block>(); here.Add(b);
                    foreach (AssemblyInstruction t in b.Tags) Add(t, b.Origin);
                    if (b.PushExit) Add(new PushInstruction(p.ExitAddress), b.Origin);
                    if (b.Term == TermKind.Branch && b.Next != next && (next == b.Else || set.GlobalLayout && b.Next.Loop > b.Else.Loop) && Turnable(b)) Turn(b);
                    bool ended = false;
                    for (int i = 0; i < b.Ops.Count; i++)
                    {
                        Op op = b.Ops[i];
                        switch (op.Kind)
                        {
                            case OpKind.Copy:
                                // COPY puts a struct into a new object each time; this gives the same bits and leaves no garbage: nothing is longer than infinity
                                if (set.GlobalStructCopy && p.Slots[op.A[0]].Type == p.Slots[op.A[1]].Type && (p.Slots[op.A[0]].Type == "UnityEngineVector3" || p.Slots[op.A[0]].Type == "UnityEngineVector2"))
                                {
                                    string t = p.Slots[op.A[0]].Type; if (infinity < 0) infinity = p.Constant(p.Context.ModuleEmitContext.GetTypeSymbol(Microsoft.CodeAnalysis.SpecialType.System_Single), float.PositiveInfinity);
                                    Push(op.A[0], op.Origin); Push(infinity, op.Origin); Push(op.A[1], op.Origin); Add(new ExternInstruction(Names.GetOrAdd(t + ".__ClampMagnitude__" + t + "_SystemSingle__" + t, s => new Named { ExternSignature = s })), op.Origin); break;
                                }
                                Add(new CopyInstruction(p.Slots[op.A[0]].Value, p.Slots[op.A[1]].Value), op.Origin); break;
                            case OpKind.Extern: foreach (int a in op.A) Push(a, op.Origin); Add(new ExternInstruction(Names.GetOrAdd(op.X.Signature, s => new Named { ExternSignature = s })), op.Origin); break;
                            case OpKind.Call:
                                if (set.EnableTCO && i == b.Ops.Count - 1 && b.Term == TermKind.Return) { Add(new JumpInstruction(Label(op.Callee.Entry)), op.Origin); ended = true; break; }
                                Value r = ReturnAddress(); Add(new PushInstruction(r), op.Origin); Add(new JumpInstruction(Label(op.Callee.Entry)), op.Origin); returns.Add((r, code.Count)); break;
                        }
                    }
                    if (ended) continue;
                    switch (b.Term)
                    {
                        case TermKind.Goto: if (b.Next != next) Add(new JumpInstruction(Label(b.Next)), b.Origin); break;
                        case TermKind.Branch: Add(new JumpIfFalseInstruction(Label(b.Else), p.Slots[b.Cond].Value), b.Origin); if (b.Next != next) Add(new JumpInstruction(Label(b.Next)), b.Origin); break;
                        case TermKind.Switch: Add(new JumpIndirectInstruction(p.Slots[b.Cond].Value), b.Origin); tables.Add((b.TableValue, b.Table)); foreach (Block t in b.Table) Label(t); break;
                        case TermKind.Return: Add(new RetInstruction(p.ReturnJump), b.Origin); break;
                        case TermKind.Exit: Add(new JumpInstruction(theEnd), b.Origin); break;
                        default: throw new OptimizerAbortException("a block without an end");
                    }
                }
            }
            // addresses
            var address = new uint[code.Count + 1]; uint at = 0; for (int i = 0; i < code.Count; i++) { address[i] = at; at += code[i].ins.Size; } address[code.Count] = at;
            var where = new Dictionary<Block, uint>(); foreach (var kv in starts) foreach (Block b in kv.Value) where[b] = address[kv.Key];
            foreach (var kv in labels) if (!where.ContainsKey(kv.Key)) throw new OptimizerAbortException("a jump to a block that is not there");
            foreach (var t in tables) foreach (Block b in t.targets) if (!where.ContainsKey(b)) throw new OptimizerAbortException("a table with a block that is not there");
            var debug = Lines(address); List<Value> keep = Kept(out int removed);

            // nothing may fail from here on
            for (int i = 0; i < code.Count; i++) code[i].ins.InstructionAddress = address[i];
            foreach (var kv in labels) kv.Key.Mark = 0; foreach (var kv in labels) kv.Value.Address = where[kv.Key];
            foreach (var r in returns) r.value.DefaultValue = address[r.after];
            foreach (var t in tables) { var a = new uint[t.targets.Length]; for (int k = 0; k < a.Length; k++) a[k] = where[t.targets[k]]; t.table.DefaultValue = a; }
            var list = new List<AssemblyInstruction>(code.Count + 1) { new Comment("UdonSharp unofficial optimizer: whole program") { InstructionAddress = 0 } }; foreach (var c in code) list.Add(c.ins);
            Instructions(p.Context.AssemblyModule) = list;
            if (debug != null) { List<MethodDebugInfo> d = DebugInfos(p.Context.ModuleEmitContext.DebugInfo); d.Clear(); d.AddRange(debug); }
            foreach (ValueTable t in UdonSharpOptimizer.Passes.VariableReductionPass.GatherTables(p.Context)) t.Values.Clear();
            p.Context.AssemblyModule.RootTable.Values.AddRange(keep); p.Context.RemovedValues = removed;
            p.Context.RemovedInstrs = (int)((long)before - at) / 8;
        }

        // ------------------------------------------------------------------ line numbers

        private List<MethodDebugInfo> Lines(uint[] address)
        {
            List<MethodDebugInfo> old = DebugInfos(p.Context.ModuleEmitContext.DebugInfo); if (old == null) return null;
            var sorted = new List<MethodDebugInfo>(old); sorted.Sort((a, b) => a.methodStartAddress.CompareTo(b.methodStartAddress));
            var made = new List<MethodDebugInfo>(); MethodDebugInfo from = null, cur = null; int line = -1, chr = -1;
            for (int i = 0; i < code.Count; i++)
            {
                if (code[i].ins.Size == 0) continue; uint o = code[i].origin; int lo = 0, hi = sorted.Count - 1; while (lo < hi) { int mid = (lo + hi + 1) / 2; if (sorted[mid].methodStartAddress <= o) lo = mid; else hi = mid - 1; }
                if (sorted.Count == 0) return null; MethodDebugInfo src = sorted[lo]; int l = 0, c = 0;
                if (src.debugMarkers != null && src.debugMarkers.Count > 0)
                {
                    int a = 0, z = src.debugMarkers.Count - 1; while (a < z) { int mid = (a + z + 1) / 2; if (src.debugMarkers[mid].startInstruction <= (int)o) a = mid; else z = mid - 1; }
                    l = src.debugMarkers[a].startLine; c = src.debugMarkers[a].startChar;
                }
                if (src != from)
                {
                    if (cur != null) cur.methodEndAddress = address[i];
                    cur = new MethodDebugInfo { methodName = src.methodName, containingFilePath = src.containingFilePath, methodStartAddress = address[i], debugMarkers = new List<MethodDebugMarker>() }; made.Add(cur); from = src; line = -1;
                }
                if (l != line || c != chr) { cur.debugMarkers.Add(new MethodDebugMarker { startInstruction = (int)address[i], startLine = l, startChar = c }); line = l; chr = c; }
            }
            if (cur != null) cur.methodEndAddress = address[code.Count];
            return made;
        }

        // ------------------------------------------------------------------ the heap

        private List<Value> Kept(out int removed)
        {
            var weight = new Dictionary<string, long>(); int n = 0; var first = new Dictionary<string, int>();
            void Use(Value v, long w) { weight.TryGetValue(v.UniqueID, out long x); weight[v.UniqueID] = x + w; if (!first.ContainsKey(v.UniqueID)) first[v.UniqueID] = n++; }
            foreach (Method m in p.Methods) foreach (Block b in m.Blocks)
            {
                long w = 1; for (int k = 0; k < Math.Min(5, b.Loop); k++) w *= 8;
                foreach (Op op in b.Ops) if (op.A != null) foreach (int s in op.A) Use(p.Slots[s].Value, w);
                if (b.Term == TermKind.Branch || b.Term == TermKind.Switch) Use(p.Slots[b.Cond].Value, w);
            }
            foreach (var r in returns) Use(r.value, 1); if (infinity >= 0) Use(p.Slots[infinity].Value, 1); Use(p.ReturnJump, 1); if (p.ExitAddress != null) Use(p.ExitAddress, 1);
            var keep = new List<Value>(); var seen = new HashSet<string>(); removed = 0;
            foreach (ValueTable t in UdonSharpOptimizer.Passes.VariableReductionPass.GatherTables(p.Context))
            {
                foreach (Value v in t.Values)
                {
                    if (!seen.Add(v.UniqueID)) continue; bool ours = (v.Flags & (Value.ValueFlags.Internal | Value.ValueFlags.Local | Value.ValueFlags.Constant | Value.ValueFlags.UdonThis)) != 0 || (v.Flags & Value.ValueFlags.InternalGlobal) != 0;
                    if (!ours && (v.Flags & Value.ValueFlags.Parameter) != 0 && p.ByName.TryGetValue(v.UniqueID, out int id) && !p.Slots[id].Shared && !p.Slots[id].Fixed) ours = v.UniqueID.EndsWith("__intnlparam", StringComparison.Ordinal); // the others have names that another behaviour may ask for, even if UdonSharp happened not to export the method
                    if (ours && !weight.ContainsKey(v.UniqueID)) { removed++; continue; }
                    keep.Add(v);
                }
            }
            if (set.GlobalOrder)
            {
                // what is used most lies together; the fields keep their order among themselves, for the sync and the public variables
                var a = new List<Value>(); var b = new List<Value>(); foreach (Value v in keep) ((v.Flags & (Value.ValueFlags.Internal | Value.ValueFlags.Local | Value.ValueFlags.Constant | Value.ValueFlags.UdonThis | Value.ValueFlags.InternalGlobal | Value.ValueFlags.Parameter)) != 0 ? b : a).Add(v);
                if (set.GlobalOrderByUse)
                {
                    // the way through the events of every frame, method after method as they are called; then the rest
                    var use = new Dictionary<string, int>(); var been = new HashSet<Method>();
                    void Walk(Method m) { if (!been.Add(m)) return; foreach (Block block in Order(m)) { foreach (Op op in block.Ops) { if (op.Kind == OpKind.Call) { Walk(op.Callee); continue; } foreach (int s in op.A) See(p.Slots[s].Value); } if (block.Term == TermKind.Branch || block.Term == TermKind.Switch) See(p.Slots[block.Cond].Value); } }
                    void See(Value v) { if (!use.ContainsKey(v.UniqueID)) use[v.UniqueID] = use.Count; }
                    foreach (Method m in p.Methods) if (m.Exported && (m.Name == "Update" || m.Name == "LateUpdate" || m.Name == "FixedUpdate" || m.Name == "PostLateUpdate")) Walk(m); foreach (Method m in p.Methods) Walk(m);
                    // fields that nobody sets in the editor and that are not synced may move too; the others keep their order for the sync and the public variables
                    foreach (Value v in new List<Value>(a)) if (v.AssociatedSymbol is FieldSymbol f && !f.IsSerialized && !f.IsSynced) { a.Remove(v); b.Add(v); }
                    int At(Value v) => use.TryGetValue(v.UniqueID, out int u) ? u : int.MaxValue; b.Sort((x, y) => { int u = At(x).CompareTo(At(y)); return u != 0 ? u : string.CompareOrdinal(x.UniqueID, y.UniqueID); }); b.AddRange(a); return b;
                }
                b.Sort((x, y) => { weight.TryGetValue(x.UniqueID, out long wx); weight.TryGetValue(y.UniqueID, out long wy); if (wx != wy) return wy.CompareTo(wx); first.TryGetValue(x.UniqueID, out int fx); first.TryGetValue(y.UniqueID, out int fy); return fx != fy ? fx.CompareTo(fy) : string.CompareOrdinal(x.UniqueID, y.UniqueID); });
                keep = b; keep.AddRange(a);
            }
            return keep;
        }
    }
}
