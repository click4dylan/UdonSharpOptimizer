using HarmonyLib;
using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Reflection;
using System.Security.Cryptography;
using System.Text;
using System.Threading;
using UdonSharp.Compiler;
using UdonSharp.Compiler.Assembly;
using UdonSharp.Compiler.Assembly.Instructions;
using UdonSharp.Compiler.Emit;
using UdonSharp.Compiler.Symbols;
using UnityEngine;

namespace UdonSharpOptimizer.Global
{
    /// <summary>
    /// Keeps the optimized form of every program in Library/UdonOptimizerCache. The name of an entry is the SHA-256 of everything the optimizer reads: the whole program as UdonSharp made it, the settings,
    /// and the identity of every assembly that takes part. Anything that cannot be written down exactly makes the program one that is not kept, never one that is guessed.
    /// </summary>
    internal static class ProgramCache
    {
        private const string Folder = "Library/UdonOptimizerCache", Magic = "UOC4";
        private const long MaxBytes = 256L << 20;

        private sealed class Named : IExternSymbol { public string ExternSignature { get; set; } }

        private static readonly AccessTools.FieldRef<object, List<AssemblyInstruction>> Instructions = AccessTools.FieldRefAccess<List<AssemblyInstruction>>(typeof(AssemblyModule), "_instructions");
        private static readonly AccessTools.FieldRef<object, List<MethodDebugInfo>> DebugInfos = AccessTools.FieldRefAccess<List<MethodDebugInfo>>(typeof(AssemblyDebugInfo), "_methodDebugInfos");

        private static string _folder, _tools; private static int _hits, _misses, _unfit; private static readonly System.Collections.Concurrent.ConcurrentQueue<string> Missed = new System.Collections.Concurrent.ConcurrentQueue<string>();
        public static int Hits => _hits; public static int Misses => _misses; public static int Unfit => _unfit;

        /// <summary>Before programs are emitted in parallel.</summary>
        internal static void Begin(OptimizerSettings set)
        {
            _hits = _misses = _unfit = 0; while (Missed.TryDequeue(out _)) { } _folder = null; if (!set.GlobalCache) return;
            try { _tools = Tools(); Directory.CreateDirectory(Folder); _folder = Path.GetFullPath(Folder); ReadEntries(); }
            catch (Exception ex) { Debug.LogWarning("[Optimizer] no cache: " + ex.Message); _folder = null; }
        }

        internal static bool On => _folder != null;

        // ------------------------------------------------------------------ entry points

        private const string EntriesFile = "entries.txt"; private static Dictionary<string, string> _last = new Dictionary<string, string>(); private static System.Collections.Concurrent.ConcurrentDictionary<string, string> _now = new System.Collections.Concurrent.ConcurrentDictionary<string, string>();
        private static readonly System.Collections.Concurrent.ConcurrentQueue<string> Differ = new System.Collections.Concurrent.ConcurrentQueue<string>();

        private static void ReadEntries()
        {
            _last = new Dictionary<string, string>(); _now = new System.Collections.Concurrent.ConcurrentDictionary<string, string>(); while (Differ.TryDequeue(out _)) { }
            string path = Path.Combine(_folder, EntriesFile); if (!File.Exists(path)) return; foreach (string l in File.ReadAllLines(path)) { int t = l.IndexOf('\t'); if (t > 0) _last[l.Substring(0, t)] = l.Substring(t + 1); }
        }

        /// <summary>Whether a program has the entry points that it had in the last compile (or was not in it). If not, nothing kept is used for it, and the log says which ones differ.</summary>
        internal static bool SameEntries(Entry e, OptimizerContext context)
        {
            var names = new SortedSet<string>(StringComparer.Ordinal); foreach (AssemblyInstruction i in context.Instrs) { if (i is ExportTag x) names.Add(x.ExportedMethod.ExportedMethodAddress.AddressString ?? "?"); else if (i is FieldCallbackExportTag f) names.Add("_onVarChange_" + f.ExportedField.Name); }
            string id = (context.ModuleEmitContext.CompileContext.Options.IsEditorBuild ? "editor " : "build ") + e.Name, now = string.Join(" ", names); _now[id] = now;
            if (!_last.TryGetValue(id, out string last) || last == now) return true;
            var was = new SortedSet<string>(last.Split(new[] { ' ' }, StringSplitOptions.RemoveEmptyEntries), StringComparer.Ordinal); var gone = was.Except(names).ToArray(); var more = names.Except(was).ToArray();
            Differ.Enqueue(e.Name + (gone.Length > 0 ? ", gone: " + string.Join(" ", gone) : "") + (more.Length > 0 ? ", new: " + string.Join(" ", more) : "")); Missed.Enqueue(e.Name); Interlocked.Increment(ref _misses); return false;
        }

        private static void WriteEntries()
        {
            foreach (string d in Differ) Debug.LogWarning("[Optimizer] other entry points than in the last compile: " + d + ". Nothing kept was used for it. If neither this script nor one that uses it was changed, compile again: UdonSharp may have lost an entry point, and calls to it would do nothing");
            foreach (var kv in _now) _last[kv.Key] = kv.Value; var lines = new List<string>(); foreach (var kv in _last) lines.Add(kv.Key + "\t" + kv.Value); lines.Sort(StringComparer.Ordinal); File.WriteAllLines(Path.Combine(_folder, EntriesFile), lines);
        }

        // which code does the work: the optimizer, UdonSharp, the VM, its wrapper and the engine
        private static string Tools()
        {
            // for developers: does a changed optimizer still make the same programs? (with GlobalCacheCheck)
            if (Environment.GetEnvironmentVariable("UDON_OPT_SAMETOOLS") == "1") return "any";
            var o = new List<string> { Optimizer.Version, Environment.Version.ToString() };
            foreach (Assembly a in AppDomain.CurrentDomain.GetAssemblies())
            {
                if (a.IsDynamic) continue; string n = a.GetName().Name;
                if (a == typeof(ProgramCache).Assembly || n == "UdonSharp.Editor" || n == "UdonSharp.Runtime" || n.StartsWith("VRC.Udon", StringComparison.Ordinal) || n.StartsWith("VRCSDK", StringComparison.Ordinal) || n == "UnityEngine.CoreModule" || n == "mscorlib") o.Add(n + " " + a.ManifestModule.ModuleVersionId);
            }
            o.Sort(StringComparer.Ordinal); return string.Join("\n", o);
        }

        private sealed class Unwritable : Exception { public Unwritable(string what) : base(what) { } }

        /// <summary>One program before it is changed: its key, and the numbers by which an entry names its variables and labels.</summary>
        internal sealed class Entry
        {
            public string Key, Name;
            private readonly OptimizerContext context; private readonly List<Value> values = new List<Value>(); private readonly Dictionary<Value, int> number = new Dictionary<Value, int>();
            private readonly Dictionary<AssemblyInstruction, int> tags = new Dictionary<AssemblyInstruction, int>(); private readonly List<AssemblyInstruction> tagList = new List<AssemblyInstruction>();

            private Entry(OptimizerContext context) { this.context = context; Name = context.ModuleEmitContext.EmitType.ToString(); }

            private int Number(Value v) { if (v == null) return -1; if (number.TryGetValue(v, out int n)) return n; n = values.Count; values.Add(v); number.Add(v, n); return n; }

            /// <summary>Null if the program holds something that cannot be written down exactly.</summary>
            public static Entry Of(OptimizerContext context, OptimizerSettings set, Facts facts = null)
            {
                var e = new Entry(context);
                try
                {
                    using (var m = new MemoryStream(1 << 20))
                    {
                        using (var w = new BinaryWriter(m, Encoding.UTF8, true)) e.Describe(w, set, facts);
                        using (var sha = SHA256.Create()) e.Key = BitConverter.ToString(sha.ComputeHash(m.GetBuffer(), 0, (int)m.Length)).Replace("-", "");
                    }
                    return e;
                }
                catch (Unwritable x) { Interlocked.Increment(ref _unfit); Debug.Log("[Optimizer] " + e.Name + " is not kept in the cache: " + x.Message); return null; }
            }

            private void Describe(BinaryWriter w, OptimizerSettings set, Facts facts)
            {
                w.Write(Magic); w.Write(_tools ?? ""); w.Write(Name); w.Write(facts == null ? "" : "scene\n" + facts.Text());
                foreach (FieldInfo f in typeof(OptimizerSettings).GetFields(BindingFlags.Public | BindingFlags.Instance))
                {
                    if (f.Name == nameof(OptimizerSettings.GlobalCache) || f.Name == nameof(OptimizerSettings.GlobalCacheCheck) || f.Name == nameof(OptimizerSettings.SceneOptimizer) || f.Name == nameof(OptimizerSettings.WriteReport) || f.Name == nameof(OptimizerSettings.ReportCounts)) continue; object v = f.GetValue(set);
                    w.Write(f.Name); w.Write(v is string[] a ? string.Join("\n", a) : Convert.ToString(v, CultureInfo.InvariantCulture) ?? "");
                }
                foreach (ValueTable t in UdonSharpOptimizer.Passes.VariableReductionPass.GatherTables(context)) { w.Write((byte)1); w.Write(t.Values.Count); foreach (Value v in t.Values) w.Write(Number(v)); }
                w.Write((byte)2); w.Write(context.AssemblyModule.CurrentAddress); w.Write(context.Instrs.Count);
                foreach (AssemblyInstruction i in context.Instrs)
                {
                    w.Write((byte)i.GetKind()); w.Write(i.InstructionAddress);
                    switch (i)
                    {
                        case NopInstruction _: break;
                        case Comment c: w.Write(c.Comment ?? ""); break;
                        case ExportTag _: case FieldCallbackExportTag _: tags.Add(i, tagList.Count); tagList.Add(i); w.Write(i.GetType().Name); w.Write(Text(i)); break;
                        case SyncTag s: w.Write(Number(s.SyncedValue)); w.Write((int)s.SyncMode); break;
                        case PushInstruction p: w.Write(Number(p.PushValue)); break;
                        case CopyInstruction c: w.Write(Number(c.SourceValue)); w.Write(Number(c.TargetValue)); break;
                        case JumpInstruction j: w.Write(j.JumpTarget.Address); break;
                        case JumpIfFalseInstruction j: w.Write(j.JumpTarget.Address); w.Write(Number(j.ConditionValue)); break;
                        case JumpIndirectInstruction j: w.Write(Number(j.JumpTargetValue)); break;
                        case ExternInstruction x: w.Write(x.Extern.ExternSignature); break;
                        case ExternSetInstruction x: w.Write(x.Extern.ExternSetSignature); break;
                        case ExternGetInstruction x: w.Write(x.Extern.ExternGetSignature); break;
                        case RetInstruction r: w.Write(Number(r.RetValRef)); break;
                        default: throw new Unwritable("the instruction " + i.GetType().Name);
                    }
                }
                w.Write((byte)3);
                foreach (var kv in Program.Linkages(context.ModuleEmitContext))
                {
                    w.Write((byte)1); w.Write(kv.Key.Name ?? ""); w.Write(kv.Value.MethodLabel.Address); w.Write(Number(kv.Value.ReturnValue)); w.Write(kv.Value.ParameterValues.Length); foreach (Value v in kv.Value.ParameterValues) w.Write(Number(v));
                }
                w.Write((byte)4); WriteLines(w, DebugInfos(context.ModuleEmitContext.DebugInfo));
                w.Write((byte)5); w.Write(values.Count);
                foreach (Value v in values)
                {
                    w.Write(v.UniqueID); w.Write((int)v.Flags); w.Write(v.UdonType.ExternSignature); w.Write(v.UdonType.SystemType?.AssemblyQualifiedName ?? ""); w.Write(v.UserType.ToString() ?? ""); w.Write(v.AssociatedSymbol == null ? "" : v.AssociatedSymbol.GetType().Name); Write(w, v.DefaultValue);
                }
            }
            private static string Text(AssemblyInstruction i) { var b = new StringBuilder(); i.WriteAssembly(b); return b.ToString(); }

            // ------------------------------------------------------------------ the optimized program

            private Dictionary<Value, int> made; private List<Value> madeList;
            private int Ref(Value v)
            {
                if (number.TryGetValue(v, out int n)) return n; if (made.TryGetValue(v, out n)) return n;
                n = -2 - madeList.Count; made.Add(v, n); madeList.Add(v); return n;
            }

            // the type of a variable that the optimizer made: that of one that was there, or one of the few it asks for by itself (a table of addresses, true and false, numbers)
            private static readonly Microsoft.CodeAnalysis.SpecialType[] Asked = { Microsoft.CodeAnalysis.SpecialType.System_Boolean, Microsoft.CodeAnalysis.SpecialType.System_Int32, Microsoft.CodeAnalysis.SpecialType.System_UInt32, Microsoft.CodeAnalysis.SpecialType.System_Single, Microsoft.CodeAnalysis.SpecialType.System_String };
            private TypeSymbol TypeOf(int like)
            {
                if (like >= 0) return values[like].UserType; int k = -2 - like; EmitContext e = context.ModuleEmitContext; if (k >= 100) return e.GetTypeSymbol(Asked[k - 100]).MakeArrayType(e); return e.GetTypeSymbol(Asked[k]);
            }
            private int Like(TypeSymbol t)
            {
                int n = values.FindIndex(x => ReferenceEquals(x.UserType, t)); if (n >= 0) return n;
                for (int k = 0; k < Asked.Length; k++) { if (ReferenceEquals(TypeOf(-2 - k), t)) return -2 - k; if (t.IsArray && ReferenceEquals(TypeOf(-102 - k), t)) return -102 - k; }
                return -1;
            }

            /// <summary>The program as it is in the module now, in the numbers of the program as it was. Null if something cannot be written down.</summary>
            public byte[] Record()
            {
                made = new Dictionary<Value, int>(); madeList = new List<Value>();
                try
                {
                    using (var m = new MemoryStream()) using (var w = new BinaryWriter(m, Encoding.UTF8))
                    {
                        List<AssemblyInstruction> code = Instructions(context.AssemblyModule); w.Write(code.Count);
                        foreach (AssemblyInstruction i in code)
                        {
                            w.Write((byte)i.GetKind()); w.Write(i.InstructionAddress);
                            switch (i)
                            {
                                case Comment c: w.Write(c.Comment ?? ""); break;
                                case ExportTag _: case FieldCallbackExportTag _: if (!tags.TryGetValue(i, out int t)) throw new Unwritable("a new entry"); w.Write(t); break;
                                case PushInstruction p: w.Write(Ref(p.PushValue)); break;
                                case CopyInstruction c: w.Write(Ref(c.SourceValue)); w.Write(Ref(c.TargetValue)); break;
                                case JumpInstruction j: w.Write(j.JumpTarget.Address); break;
                                case JumpIfFalseInstruction j: w.Write(j.JumpTarget.Address); w.Write(Ref(j.ConditionValue)); break;
                                case JumpIndirectInstruction j: w.Write(Ref(j.JumpTargetValue)); break;
                                case ExternInstruction x: w.Write(x.Extern.ExternSignature); break;
                                case RetInstruction r: w.Write(Ref(r.RetValRef)); break;
                                default: throw new Unwritable("the instruction " + i.GetType().Name);
                            }
                        }
                        List<Value> heap = context.AssemblyModule.RootTable.Values; w.Write(heap.Count);
                        foreach (Value v in heap)
                        {
                            int n = Ref(v); w.Write(n); bool address = n >= 0 && v.Flags == Value.ValueFlags.InternalGlobal && (v.DefaultValue is uint || v.DefaultValue is uint[]); w.Write(address); if (address) Write(w, v.DefaultValue);
                        }
                        w.Write(madeList.Count);
                        foreach (Value v in madeList)
                        {
                            int like = Like(v.UserType); if (like == -1) throw new Unwritable("a new variable of a type of its own, " + v.UserType);
                            w.Write(v.UniqueID); w.Write((int)v.Flags); w.Write(like); Write(w, v.DefaultValue);
                        }
                        WriteLines(w, DebugInfos(context.ModuleEmitContext.DebugInfo)); w.Write(context.RemovedInstrs); w.Write(context.RemovedValues); w.Write(context.RemovedThis);
                        w.Write(context.Notes.Count); foreach (Note n in context.Notes) { w.Write((byte)n.Kind); w.Write(n.Origin); w.Write(n.Saved); w.Write(n.About ?? ""); }
                        w.Flush(); return m.ToArray();
                    }
                }
                catch (Unwritable x) { Interlocked.Increment(ref _unfit); Debug.Log("[Optimizer] " + Name + " is not kept in the cache: " + x.Message); return null; }
            }

            /// <summary>Puts a kept program into the module. Everything is read and made first; nothing is changed if anything is amiss.</summary>
            public bool Restore(byte[] data)
            {
                List<AssemblyInstruction> code; List<Value> heap; List<MethodDebugInfo> lines; var defaults = new List<(Value v, object d)>(); var raw = new List<(InstructionKind kind, uint at, int a, int b, uint to, string s)>(); var notes = new List<Note>(); int ri, rv, rt;
                try
                {
                    using (var r = new BinaryReader(new MemoryStream(data), Encoding.UTF8))
                    {
                        var labels = new Dictionary<uint, JumpLabel>(); JumpLabel Label(uint a) { if (!labels.TryGetValue(a, out JumpLabel l)) labels[a] = l = new JumpLabel { Address = a }; return l; }
                        // variables come after the code that names them: their numbers are looked up once they are made
                        int n = r.ReadInt32();
                        for (int i = 0; i < n; i++)
                        {
                            var kind = (InstructionKind)r.ReadByte(); uint at = r.ReadUInt32(); int a = 0, b = 0; uint to = 0; string s = null;
                            switch (kind)
                            {
                                case InstructionKind.Comment: case InstructionKind.Extern: s = r.ReadString(); break;
                                case InstructionKind.ExportTag: case InstructionKind.Push: case InstructionKind.JumpIndirect: case InstructionKind.Return: a = r.ReadInt32(); break;
                                case InstructionKind.Copy: a = r.ReadInt32(); b = r.ReadInt32(); break;
                                case InstructionKind.Jump: to = r.ReadUInt32(); break;
                                case InstructionKind.JumpIfFalse: to = r.ReadUInt32(); a = r.ReadInt32(); break;
                                default: return false;
                            }
                            raw.Add((kind, at, a, b, to, s));
                        }
                        n = r.ReadInt32(); var order = new List<int>(n); for (int i = 0; i < n; i++) { int v = r.ReadInt32(); order.Add(v); if (r.ReadBoolean()) defaults.Add((values[v], Read(r))); }
                        n = r.ReadInt32(); var fresh = new List<Value>(n);
                        for (int i = 0; i < n; i++) { string id = r.ReadString(); var flags = (Value.ValueFlags)r.ReadInt32(); int like = r.ReadInt32(); fresh.Add(new Value(context.AssemblyModule.RootTable, id, TypeOf(like), flags) { DefaultValue = Read(r) }); }
                        lines = ReadLines(r); ri = r.ReadInt32(); rv = r.ReadInt32(); rt = r.ReadInt32(); n = r.ReadInt32(); for (int i = 0; i < n; i++) notes.Add(new Note { Kind = (Kind)r.ReadByte(), Origin = r.ReadUInt32(), Saved = r.ReadSingle(), About = r.ReadString() }); if (r.BaseStream.Position != data.Length) return false;
                        Value V(int k) => k >= 0 ? values[k] : fresh[-2 - k];
                        heap = order.ConvertAll(V); code = new List<AssemblyInstruction>(raw.Count);
                        foreach (var x in raw)
                        {
                            switch (x.kind)
                            {
                                case InstructionKind.Comment: code.Add(new Comment(x.s)); break;
                                case InstructionKind.Extern: code.Add(new ExternInstruction(new Named { ExternSignature = x.s })); break;
                                case InstructionKind.ExportTag: code.Add(tagList[x.a]); break;
                                case InstructionKind.Push: code.Add(new PushInstruction(V(x.a))); break;
                                case InstructionKind.JumpIndirect: code.Add(new JumpIndirectInstruction(V(x.a))); break;
                                case InstructionKind.Return: code.Add(new RetInstruction(V(x.a))); break;
                                case InstructionKind.Copy: code.Add(new CopyInstruction(V(x.a), V(x.b))); break;
                                case InstructionKind.Jump: code.Add(new JumpInstruction(Label(x.to))); break;
                                default: code.Add(new JumpIfFalseInstruction(Label(x.to), V(x.a))); break;
                            }
                        }
                    }
                }
                catch (Exception x) when (x is IOException || x is ArgumentException || x is Unwritable || x is InvalidCastException || x is NullReferenceException || x is TypeLoadException || x is OverflowException || x is IndexOutOfRangeException) { return false; }
                // nothing may fail from here on
                for (int i = 0; i < code.Count; i++) code[i].InstructionAddress = raw[i].at;
                foreach (var d in defaults) d.v.DefaultValue = d.d;
                Instructions(context.AssemblyModule) = code; List<MethodDebugInfo> was = DebugInfos(context.ModuleEmitContext.DebugInfo); if (was != null && lines != null) { was.Clear(); was.AddRange(lines); }
                foreach (ValueTable t in UdonSharpOptimizer.Passes.VariableReductionPass.GatherTables(context)) t.Values.Clear();
                context.AssemblyModule.RootTable.Values.AddRange(heap); context.RemovedInstrs = ri; context.RemovedValues = rv; context.RemovedThis = rt; context.Notes.Clear(); context.Notes.AddRange(notes);
                return true;
            }
        }

        // ------------------------------------------------------------------ values

        private static void Write(BinaryWriter w, object v)
        {
            switch (v)
            {
                case null: w.Write((byte)0); return;
                case bool x: w.Write((byte)1); w.Write(x); return;
                case int x: w.Write((byte)2); w.Write(x); return;
                case uint x: w.Write((byte)3); w.Write(x); return;
                case float x: w.Write((byte)4); w.Write(BitConverter.GetBytes(x)); return;
                case double x: w.Write((byte)5); w.Write(BitConverter.DoubleToInt64Bits(x)); return;
                case string x: w.Write((byte)6); w.Write(x.Length); foreach (char c in x) w.Write((ushort)c); return; // unpaired surrogates too
                case long x: w.Write((byte)7); w.Write(x); return;
                case ulong x: w.Write((byte)8); w.Write(x); return;
                case short x: w.Write((byte)9); w.Write(x); return;
                case ushort x: w.Write((byte)10); w.Write(x); return;
                case byte x: w.Write((byte)11); w.Write(x); return;
                case sbyte x: w.Write((byte)12); w.Write(x); return;
                case char x: w.Write((byte)13); w.Write((ushort)x); return;
                case Vector2 x: w.Write((byte)14); Floats(w, x.x, x.y); return;
                case Vector3 x: w.Write((byte)15); Floats(w, x.x, x.y, x.z); return;
                case Vector4 x: w.Write((byte)16); Floats(w, x.x, x.y, x.z, x.w); return;
                case Quaternion x: w.Write((byte)17); Floats(w, x.x, x.y, x.z, x.w); return;
                case Color x: w.Write((byte)18); Floats(w, x.r, x.g, x.b, x.a); return;
                case Enum x: w.Write((byte)19); w.Write(x.GetType().AssemblyQualifiedName); w.Write(Convert.ToString(Convert.ChangeType(x, Enum.GetUnderlyingType(x.GetType()), CultureInfo.InvariantCulture), CultureInfo.InvariantCulture)); return;
                case Type x: if (x.AssemblyQualifiedName == null) break; w.Write((byte)20); w.Write(x.AssemblyQualifiedName); return;
                case Array x: if (x.Rank != 1) break; w.Write((byte)21); w.Write(x.GetType().GetElementType().AssemblyQualifiedName ?? throw new Unwritable("an array of a type without a name")); w.Write(x.Length); foreach (object e in x) Write(w, e); return;
            }
            // any other struct (Ray, Matrix4x4, decimal ...): all its fields, private ones too, one after the other. A class is refused: it may hold more than one sees
            Type s = v.GetType(); if (!s.IsValueType || s.IsPrimitive || s.AssemblyQualifiedName == null) throw new Unwritable("a value of type " + s);
            FieldInfo[] all = s.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic); Array.Sort(all, (a, b) => a.MetadataToken.CompareTo(b.MetadataToken)); w.Write((byte)22); w.Write(s.AssemblyQualifiedName); w.Write(all.Length); foreach (FieldInfo f in all) { w.Write(f.Name); Write(w, f.GetValue(v)); }
        }
        private static void Floats(BinaryWriter w, params float[] f) { foreach (float x in f) w.Write(BitConverter.GetBytes(x)); }

        private static object Read(BinaryReader r)
        {
            float F() => BitConverter.ToSingle(r.ReadBytes(4), 0); byte k = r.ReadByte();
            switch (k)
            {
                case 0: return null; case 1: return r.ReadBoolean(); case 2: return r.ReadInt32(); case 3: return r.ReadUInt32(); case 4: return F(); case 5: return BitConverter.Int64BitsToDouble(r.ReadInt64());
                case 6: { var c = new char[r.ReadInt32()]; for (int i = 0; i < c.Length; i++) c[i] = (char)r.ReadUInt16(); return new string(c); }
                case 7: return r.ReadInt64(); case 8: return r.ReadUInt64(); case 9: return r.ReadInt16(); case 10: return r.ReadUInt16(); case 11: return r.ReadByte(); case 12: return r.ReadSByte(); case 13: return (char)r.ReadUInt16();
                case 14: return new Vector2(F(), F()); case 15: return new Vector3(F(), F(), F()); case 16: return new Vector4(F(), F(), F(), F()); case 17: return new Quaternion(F(), F(), F(), F()); case 18: return new Color(F(), F(), F(), F());
                case 21: { Type t = Type.GetType(r.ReadString(), true); Array a = Array.CreateInstance(t, r.ReadInt32()); for (int i = 0; i < a.Length; i++) a.SetValue(Read(r), i); return a; }
                default: throw new Unwritable("kind " + k); // the optimizer makes no values of the other kinds
            }
        }

        private static void WriteLines(BinaryWriter w, List<MethodDebugInfo> d)
        {
            w.Write(d == null ? -1 : d.Count); if (d == null) return;
            foreach (MethodDebugInfo m in d)
            {
                w.Write(m.methodName ?? ""); w.Write(m.containingFilePath ?? ""); w.Write(m.methodStartAddress); w.Write(m.methodEndAddress); w.Write(m.debugMarkers == null ? -1 : m.debugMarkers.Count);
                if (m.debugMarkers != null) foreach (MethodDebugMarker k in m.debugMarkers) { w.Write(k.startInstruction); w.Write(k.startLine); w.Write(k.startChar); }
            }
        }
        private static List<MethodDebugInfo> ReadLines(BinaryReader r)
        {
            int n = r.ReadInt32(); if (n < 0) return null; var d = new List<MethodDebugInfo>();
            for (int i = 0; i < n; i++)
            {
                var m = new MethodDebugInfo { methodName = r.ReadString(), containingFilePath = r.ReadString(), methodStartAddress = r.ReadUInt32(), methodEndAddress = r.ReadUInt32() }; int k = r.ReadInt32();
                if (k >= 0) { m.debugMarkers = new List<MethodDebugMarker>(); for (int j = 0; j < k; j++) m.debugMarkers.Add(new MethodDebugMarker { startInstruction = r.ReadInt32(), startLine = r.ReadInt32(), startChar = r.ReadInt32() }); }
                d.Add(m);
            }
            return d;
        }

        // ------------------------------------------------------------------ files

        private static string PathOf(Entry e) => Path.Combine(_folder, e.Key + ".bin");

        /// <summary>What is kept under this key; null if nothing is, or if the file is cut or damaged.</summary>
        internal static byte[] Find(Entry e)
        {
            string path = PathOf(e);
            try
            {
                if (!File.Exists(path)) { Missed.Enqueue(e.Name); Interlocked.Increment(ref _misses); return null; }
                byte[] all = File.ReadAllBytes(path), data = null;
                try
                {
                    using (var r = new BinaryReader(new MemoryStream(all), Encoding.UTF8))
                        if (r.ReadString() == Magic && r.ReadString() == e.Key)
                        {
                            int size = r.ReadInt32(), packed = r.ReadInt32(); byte[] sum = r.ReadBytes(32);
                            if (size >= 0 && size < 1 << 28 && packed == all.Length - r.BaseStream.Position)
                            {
                                byte[] body = r.ReadBytes(packed), into = new byte[size]; int at = 0; using (var z = new DeflateStream(new MemoryStream(body), CompressionMode.Decompress)) while (at < size) { int got = z.Read(into, at, size - at); if (got <= 0) break; at += got; }
                                using (var sha = SHA256.Create()) if (at == size && Same(sha.ComputeHash(into), sum)) data = into;
                            }
                        }
                }
                catch (Exception x) when (x is IOException || x is InvalidDataException || x is ArgumentException || x is FormatException) { data = null; }
                if (data == null) { Debug.Log("[Optimizer] the kept program of " + e.Name + " is damaged and is made anew"); File.Delete(path); Interlocked.Increment(ref _misses); return null; }
                Interlocked.Increment(ref _hits); File.SetLastWriteTimeUtc(path, DateTime.UtcNow); // the oldest ones go first
                return data;
            }
            catch (Exception x) when (x is IOException || x is UnauthorizedAccessException) { Interlocked.Increment(ref _misses); return null; }
        }

        internal static void Keep(Entry e, byte[] data)
        {
            if (data == null) return; string tmp = null;
            try
            {
                byte[] body; using (var m = new MemoryStream()) { using (var z = new DeflateStream(m, System.IO.Compression.CompressionLevel.Fastest, true)) z.Write(data, 0, data.Length); body = m.ToArray(); }
                byte[] sum; using (var sha = SHA256.Create()) sum = sha.ComputeHash(data);
                string path = PathOf(e); tmp = path + "." + Guid.NewGuid().ToString("N") + ".tmp";
                using (var w = new BinaryWriter(File.Create(tmp), Encoding.UTF8)) { w.Write(Magic); w.Write(e.Key); w.Write(data.Length); w.Write(body.Length); w.Write(sum); w.Write(body); }
                // a file gets its name only when it is written to the end
                if (File.Exists(path)) File.Delete(path); File.Move(tmp, path); tmp = null;
            }
            catch (Exception x) when (x is IOException || x is UnauthorizedAccessException) { }
            finally { if (tmp != null) try { File.Delete(tmp); } catch (Exception) { } }
        }

        internal static bool Same(byte[] a, byte[] b) { if (a == null || b == null || a.Length != b.Length) return false; for (int i = 0; i < a.Length; i++) if (a[i] != b[i]) return false; return true; }

        /// <summary>After a compile: what was used longest ago goes until the rest is within the limit.</summary>
        internal static void End()
        {
            if (_folder == null) return;
            try
            {
                WriteEntries();
                var files = new List<FileInfo>(new DirectoryInfo(_folder).GetFiles()); files.Sort((a, b) => b.LastWriteTimeUtc.CompareTo(a.LastWriteTimeUtc)); long sum = 0;
                foreach (FileInfo f in files) { sum += f.Length; if (sum > MaxBytes || f.Extension == ".tmp" && f.LastWriteTimeUtc < DateTime.UtcNow.AddHours(-1)) f.Delete(); }
            }
            catch (Exception x) when (x is IOException || x is UnauthorizedAccessException) { }
            Debug.Log($"[Optimizer] cache: {_hits} programs taken from it, {_misses} optimized anew" + (_unfit > 0 ? $", {_unfit} not kept" : "") + (_hits > 0 && Missed.Count > 0 && Missed.Count <= 40 ? ". Anew: " + string.Join(", ", Missed) : "")); _folder = null;
        }
    }
}
