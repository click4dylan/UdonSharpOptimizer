using System;
using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// UdonSharp's recursion stack: before a method marked [RecursiveMethod] calls, it stores its variables in one object[] and afterwards takes them back. A text that comes out of it
    /// into a variable is therefore one that the variable held before, and brings in no new name. That is not taken on trust: proven for one array of one program, or refused.
    ///  - the array is nobody's but the program's, and is only read, stored into, measured, and replaced by a longer copy of itself;
    ///  - the position in it only goes up by one after something was stored there, and down by one right before it is read;
    ///  - on every way through every method, what is read into a variable is what the same method stored from that variable, and the method leaves the position as it found it.
    /// So nothing that runs in between (a call, an event that comes in) touches what lies below, by induction over the nesting.
    /// Not covered: a behaviour that goes on after it threw inside a nested event. VRChat halts it, but an activation below the one that threw still runs to its end.
    /// </summary>
    internal static class Restores
    {
        private const string Get = "SystemObjectArray.__Get__SystemInt32__SystemObject";
        private const string Plus = "SystemInt32.__op_Addition__SystemInt32_SystemInt32__SystemInt32", Minus = "SystemInt32.__op_Subtraction__SystemInt32_SystemInt32__SystemInt32";

        private static bool Is(Op op, string module, string name) => op.Kind == OpKind.Extern && op.X.Module == module && op.X.Name == name;
        private static bool OnArray(Op op) => Is(op, "SystemObjectArray", "Get") || Is(op, "SystemObjectArray", "Set") || op.Kind == OpKind.Extern && op.X.Name == "get_Length" || Is(op, "SystemArray", "Copy");

        /// <summary>Null if every value read from the array into a variable is one that the variable held before; else what stands against it.</summary>
        public static string Prove(SceneFacts.Member m, int array, Predicate<string> byName)
        {
            // (UdonSharp's variables for the whole program, the stack and its position among them, count as seen by others everywhere else; they can only be, by their name)
            bool Ours(int s) { Slot x = m.Code.Slots[s]; return !x.Const && !x.Fixed && (!x.Shared || x.Value.Flags == UdonSharp.Compiler.Emit.Value.ValueFlags.InternalGlobal) && !byName(x.Name); }
            if (!Ours(array)) return "others can reach the array";
            // the array itself
            var copies = new HashSet<int>();
            if (m.Writers.TryGetValue(array, out var writers)) foreach (var w in writers)
            {
                if (w.op.Kind == OpKind.Copy) copies.Add(w.op.A[0]);
                else if (!OnArray(w.op) || w.arg != 0) return "the array is made by " + w.op.X?.Signature;
            }
            if (m.Uses.TryGetValue(array, out var uses)) foreach (var u in uses) if (u.op.Kind != OpKind.Extern || !OnArray(u.op) || u.arg != 0) return "the array is handed on to " + (u.op.Kind == OpKind.Copy ? "a variable" : u.op.X.Signature);
            foreach (int t in copies)
            {
                if (!Ours(t)) return "others can reach the longer copy";
                if (m.Writers.TryGetValue(t, out var made)) foreach (var w in made) if (!(Is(w.op, "SystemObjectArray", "ctor") && w.arg == w.op.A.Length - 1 || Is(w.op, "SystemArray", "Copy") && w.arg == 1)) return "the longer copy is made by " + (w.op.Kind == OpKind.Copy ? "another variable" : w.op.X.Signature);
                if (m.Uses.TryGetValue(t, out var on)) foreach (var u in on) if (!(u.op.Kind == OpKind.Copy && u.op.A[1] == array || Is(u.op, "SystemArray", "Copy") && u.arg == 1 && u.op.A[0] == array)) return "the longer copy is used otherwise";
            }
            // the position
            int at = -1;
            foreach (Block b in m.Code.AllBlocks()) foreach (Op op in b.Ops)
                if ((Is(op, "SystemObjectArray", "Get") || Is(op, "SystemObjectArray", "Set")) && op.A[0] == array) { if (at < 0) at = op.A[1]; else if (at != op.A[1]) return "it is read and written at more than one position"; }
            if (at < 0 || !Ours(at)) return "others can reach the position";
            // every way through every method
            foreach (Method method in m.Code.Methods)
            {
                var seen = new Dictionary<Block, List<int>>(); var todo = new Stack<Block>();
                bool Reach(Block b, List<int> stack)
                {
                    if (seen.TryGetValue(b, out var was)) { if (was.Count != stack.Count) return false; for (int k = 0; k < was.Count; k++) if (was[k] != stack[k]) return false; return true; }
                    seen[b] = stack; todo.Push(b); return true;
                }
                Reach(method.Entry, new List<int>()); foreach (Block b in method.Exports) Reach(b, new List<int>());
                while (todo.Count > 0)
                {
                    Block b = todo.Pop(); var stack = new List<int>(seen[b]);
                    int stored = -1, wanted = -1, moved = -1, by = 0; // stored: at the position, not yet counted. wanted: below the position, to be read now
                    foreach (Op op in b.Ops)
                    {
                        if (moved >= 0 && !(op.Kind == OpKind.Copy && op.A[0] == moved && op.A[1] == at)) moved = -1;
                        bool step = op.Kind == OpKind.Extern && (op.X.Signature == Plus || op.X.Signature == Minus) && op.A[0] == at && One(m, op.A[1]);
                        int go = 0;
                        if (step && op.Out == at) go = op.X.Signature == Plus ? 1 : -1;
                        else if (step) { moved = op.Out; by = op.X.Signature == Plus ? 1 : -1; continue; }
                        else if (moved >= 0) { go = by; moved = -1; }
                        if (go == 1) { if (stored < 0 || wanted >= 0) return "the position goes up with nothing stored"; stack.Add(stored); stored = -1; continue; }
                        if (go == -1) { if (stored >= 0 || wanted >= 0 || stack.Count == 0) return "the position goes down below where the method began"; wanted = stack[stack.Count - 1]; stack.RemoveAt(stack.Count - 1); continue; }
                        if (Is(op, "SystemObjectArray", "Set") && op.A[0] == array) { if (stored >= 0 || wanted >= 0) return "two values stored at one position"; stored = op.A[2]; continue; }
                        if (Is(op, "SystemObjectArray", "Get") && op.A[0] == array) { if (wanted < 0 || op.Out != wanted) return "a value is read back into another variable than it came from"; wanted = -1; continue; }
                        if ((stored >= 0 || wanted >= 0) && (op.Kind != OpKind.Extern || op.X.Fx != Fx.Pure)) return "something runs between a store and the position's step";
                        if (Writes(op, at)) return "the position is set otherwise";
                    }
                    if (stored >= 0 || wanted >= 0 || moved >= 0) return "a step of the stack is cut by a jump";
                    if ((b.Term == TermKind.Return || b.Term == TermKind.Exit) && stack.Count != 0) return "a method ends with values still stored";
                    foreach (Block n in b.Succ()) if (!Reach(n, stack)) return "two ways meet with different values stored";
                }
            }
            return null;
        }

        private static bool One(SceneFacts.Member m, int slot) { Slot s = m.Code.Slots[slot]; return s.Const && s.Default is int i && i == 1; }
        private static bool Writes(Op op, int slot)
        {
            if (op.Kind == OpKind.Call) return false; // a callee is held to the same rules
            if (op.HasOut && op.Out == slot) return true;
            for (int k = 0; k < op.A.Length; k++) if (op.A[k] == slot && (op.Writes >> k & 1) != 0) return true; return false;
        }
    }
}
