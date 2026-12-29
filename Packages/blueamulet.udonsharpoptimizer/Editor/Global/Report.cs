using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text;
using UdonSharp.Compiler;
using UdonSharp.Compiler.Assembly;
using UdonSharp.Compiler.Assembly.Instructions;
using UnityEngine;

namespace UdonSharpOptimizer.Global
{
    /// <summary>Logs/udon_optimizer_report.md after an upload build: what is slow, what was optimized, what was not and why. For people who do not read byte code.</summary>
    internal static class Report
    {
        private const string Path_ = "Logs/udon_optimizer_report.md";

        /// <summary>One counted line: how often it ran in a frame and what that costs by the prices of the client.</summary>
        private sealed class Counted { public string Window, Program, File, Text; public int Line; public double Runs, Ns; }

        private struct Spot : IEquatable<Spot>
        {
            public string File; public int Line; public string Method;
            public bool Equals(Spot o) => File == o.File && Line == o.Line; public override bool Equals(object o) => o is Spot s && Equals(s); public override int GetHashCode() => (File ?? "").GetHashCode() * 31 + Line;
        }

        private static string N(double v, string f = "0.0") => v.ToString(f, CultureInfo.InvariantCulture);
        private static string Plain(string program) => program.Substring(program.LastIndexOf('.') + 1);
        private static string Link(string file, int line)
        {
            if (string.IsNullOrEmpty(file) || line == 0) return "(no line)"; string f = file.Replace('\\', '/'), root = Path.GetDirectoryName(Application.dataPath).Replace('\\', '/') + "/"; if (f.StartsWith(root, StringComparison.OrdinalIgnoreCase)) f = f.Substring(root.Length);
            return "[" + Path.GetFileName(f) + ":" + line + "](../" + f.Replace(" ", "%20") + "#L" + line + ")";
        }
        private static readonly Dictionary<string, string[]> Files = new Dictionary<string, string[]>();
        private static string Text(string file, int line)
        {
            if (string.IsNullOrEmpty(file)) return ""; if (!Files.TryGetValue(file, out string[] t)) { try { t = File.ReadAllLines(file); } catch (Exception) { t = Array.Empty<string>(); } Files[file] = t; }
            string s = line > 0 && line <= t.Length ? t[line - 1].Trim() : ""; return s;
        }
        private static string Code(string s) { s = s.Replace("`", "'").Replace("|", "\\|"); return s.Length == 0 ? "" : "`" + (s.Length > 110 ? s.Substring(0, 107) + "..." : s) + "`"; }

        /// <summary>What each source line costs if every instruction made from it runs once, in ns of the client.</summary>
        private static Dictionary<Spot, double> Lines(List<AssemblyInstruction> code, List<MethodDebugInfo> info)
        {
            var o = new Dictionary<Spot, double>(); if (info == null) return o; var methods = info.Where(m => m.methodEndAddress > m.methodStartAddress).OrderBy(m => m.methodStartAddress).ToList(); int at = 0, mark = 0; string target = "";
            foreach (AssemblyInstruction i in code)
            {
                if (i.Size == 0) continue; uint a = i.InstructionAddress; while (at < methods.Count && a >= methods[at].methodEndAddress) { at++; mark = 0; } if (at >= methods.Count) break; MethodDebugInfo m = methods[at]; if (a < m.methodStartAddress) continue;
                List<MethodDebugMarker> k = m.debugMarkers; int line = 0; if (k != null && k.Count > 0) { while (mark + 1 < k.Count && k[mark + 1].startInstruction <= (int)a) mark++; line = k[mark].startLine + 1; }
                double ns = 0;
                switch (i)
                {
                    case PushInstruction p: ns = Price.Push; target = p.PushValue.UdonType.ExternSignature; break;
                    case CopyInstruction c: ns = 2 * Price.Push + Price.Copy(c.TargetValue.UdonType.ExternSignature); break;
                    case JumpInstruction _: ns = Price.Jump; break; case JumpIfFalseInstruction _: ns = Price.Push + Price.Branch; break; case JumpIndirectInstruction _: case RetInstruction _: ns = Price.Indirect; break;
                    case ExternInstruction x: ns = Extern(x.Extern.ExternSignature); break; case ExternGetInstruction x: ns = Extern(x.Extern.ExternGetSignature); break; case ExternSetInstruction x: ns = Extern(x.Extern.ExternSetSignature); break;
                }
                var s = new Spot { File = m.containingFilePath, Line = line, Method = m.methodName }; o.TryGetValue(s, out double was); o[s] = was + ns;
            }
            return o;
        }
        private static double Extern(string signature) { ExternInfo x = ExternInfo.Get(signature); return Price.Extern(x.Module, x.Name, signature, x.N) - Price.Push * Math.Max(1, x.N); }

        private static List<Counted> Counts(string path, out string about)
        {
            about = null; var o = new List<Counted>(); if (string.IsNullOrEmpty(path) || !File.Exists(path)) return o;
            foreach (string l in File.ReadLines(path))
            {
                if (l.StartsWith("#", StringComparison.Ordinal)) { about = about ?? l.Substring(1).Trim(); continue; } string[] p = l.Split('\t'); if (p.Length < 7) continue;
                if (int.TryParse(p[3], out int line) && double.TryParse(p[4], NumberStyles.Float, CultureInfo.InvariantCulture, out double runs) && double.TryParse(p[5], NumberStyles.Float, CultureInfo.InvariantCulture, out double ns)) o.Add(new Counted { Window = p[0], Program = p[1], File = p[2], Line = line, Runs = runs, Ns = ns, Text = p[6] });
            }
            return o;
        }

        private static readonly Dictionary<Kind, string> Words = new Dictionary<Kind, string>
        {
            { Kind.Setting, "field built in as a fixed value" }, { Kind.Length, "array length known, not asked" }, { Kind.NullTest, "null test gone, the answer is known" }, { Kind.KnownTest, "test with a known outcome gone" }, { Kind.Repeated, "repeated work or read gone" }, { Kind.Constant, "worked out while compiling" },
            { Kind.Inlined, "method written in place of its call" }, { Kind.WrittenOut, "short loop written out" }, { Kind.Vector, "x, y, z joined into one vector operation" }, { Kind.BeforeLoop, "done once before the loop" }, { Kind.OneSide, "done only on the side of the if that needs it" },
        };

        internal static void Write(List<SceneBuild.Made> all, SceneFacts facts, int swapped, string failed, double seconds, OptimizerSettings set)
        {
            Files.Clear(); var o = new StringBuilder(); List<Counted> counts = Counts(set.ReportCounts, out string about); var byProgram = all.ToDictionary(m => m.Name, m => m, StringComparer.Ordinal);
            // counted lines are found again by their text, as near as possible to where they were
            var files = new Dictionary<string, string>(StringComparer.Ordinal); foreach (SceneBuild.Made m in all) if (m.Original.Lines != null) foreach (MethodDebugInfo d in m.Original.Lines) if (!string.IsNullOrEmpty(d.containingFilePath)) files[Path.GetFileName(d.containingFilePath)] = d.containingFilePath;
            var runs = new Dictionary<(string, Spot), double>(); int gone = 0; var found = new Dictionary<Counted, Spot>();
            foreach (Counted c in counts)
            {
                if (!files.TryGetValue(c.File, out string f)) { gone++; continue; } Text(f, 1); string[] t = Files[f]; int best = 0; for (int k = 0; k < t.Length; k++) if (t[k].Trim() == c.Text && (best == 0 || Math.Abs(k + 1 - c.Line) < Math.Abs(best - c.Line))) best = k + 1;
                if (best == 0) { gone++; continue; } var s = new Spot { File = f, Line = best }; found[c] = s; runs.TryGetValue((c.Program, s), out double r); runs[(c.Program, s)] = Math.Max(r, c.Runs);
            }
            double Runs(string program, Spot s) => runs.TryGetValue((program, s), out double r) ? r : -1;

            // what the scene's values changed, a line for each place
            var won = new List<(double frame, double once, string text)>(); int scenePrograms = 0;
            foreach (SceneBuild.Made m in all)
            {
                if (m.Scene == null) continue; scenePrograms++; var ordinary = Lines(m.Ordinary, m.OrdinaryLines); var scene = Lines(m.Scene, m.SceneLines);
                foreach (var g in m.SceneNotes.Where(n => n.Kind == Kind.Length || n.Kind == Kind.NullTest || n.Kind == Kind.Setting).Select(n => (n, a: m.Original.At(n.Origin))).GroupBy(x => new Spot { File = x.a.file, Line = x.a.line }))
                {
                    ordinary.TryGetValue(g.Key, out double was); scene.TryGetValue(g.Key, out double now); double once = Math.Max(0, was - now), r = Runs(m.Name, g.Key);
                    string kinds = string.Join(", ", g.GroupBy(x => x.n.Kind).OrderBy(k => k.Key).Select(k => Words[k.Key] + " (" + string.Join(", ", k.Select(x => x.n.About).Distinct().Take(4)) + ")"));
                    won.Add((r < 0 ? -1 : r * once / 1000, once, "| " + Link(g.Key.File, g.Key.Line) + " | " + kinds + " | " + N(once, "0") + " | " + (r < 0 ? "not counted" : N(r * once / 1000, "0.00")) + " | " + Code(Text(g.Key.File, g.Key.Line)) + " |"));
                }
            }

            o.Append("# Udon report\n\nWritten " + DateTime.Now.ToString("yyyy-MM-dd HH:mm", CultureInfo.InvariantCulture) + " with the last upload build, optimizer " + Optimizer.Version + ".\n\n");
            o.Append("## In short\n\n- " + all.Count + " programs. " + (failed != null ? "**The scene was built with the ordinary programs, because something went wrong:** " + failed : !set.SceneOptimizer ? "The optimization for the scene is switched off (`Scene Optimizer` in the settings)." : facts.Open != null ? "**Nothing was optimized for the scene,** because any field might be written: " + facts.Open + "." : scenePrograms + " of them got a version of their own for this scene, used by " + swapped + " objects.") + "\n");
            if (won.Count > 0) o.Append("- With the scene's values, " + won.Count + " places became cheaper" + (won.Any(w => w.frame >= 0) ? "; where counts exist that is about " + N(won.Where(w => w.frame >= 0).Sum(w => w.frame)) + " us a frame, if all of them run at the same time" : "") + ".\n");
            o.Append(counts.Count > 0 ? "- The times in the tables marked *counted* come from this run: " + about + ". " + (gone > 0 ? gone + " counted lines have changed since and are left out where the source is needed.\n" : "\n") : "- There is no counted run (`" + set.ReportCounts + "`), so nothing here says what a frame costs; costs are for running a line once.\n");
            o.Append("- *Counted* means: how often a line ran was counted, and multiplied with prices measured in the VRChat desktop client. *Estimated* means: the price of the line's instructions if each runs once. Neither is a stopwatch, and a Quest is slower.\n- The scene work took " + N(seconds) + " s of the build. Your scene and the project's own programs were not changed.\n\n");

            Slow(o, all, counts, found, byProgram, about);

            o.Append("## What was optimized\n\n### With the values of this scene\n\n");
            if (won.Count == 0) o.Append("Nothing.\n\n");
            else { o.Append("Dearest first. *Saved each time* is estimated, *us a frame* uses the counts.\n\n| Where | What | Saved each time, ns | us a frame | Line |\n|---|---|---|---|---|\n"); foreach (var w in won.OrderByDescending(w => w.frame).ThenByDescending(w => w.once).Take(80)) o.Append(w.text).Append('\n'); if (won.Count > 80) o.Append("\nand " + (won.Count - 80) + " more places.\n"); o.Append('\n'); }
            o.Append("### By the ordinary optimizer, in every compile\n\n*One pass* is the price of a whole program if every instruction ran once (estimated): good for before and after, not for comparing programs. It leaves out that loops run many times. A program can get longer and still be faster, because methods and loops are written out.\n\n| Program | Instructions: UdonSharp / ordinary / scene | One pass, us: UdonSharp / ordinary / scene | What was done most |\n|---|---|---|---|\n");
            int Size(List<AssemblyInstruction> c) => c.Count(i => i.Size > 0); double Sum(List<AssemblyInstruction> c, List<MethodDebugInfo> l) => Lines(c, l).Values.Sum() / 1000;
            foreach (var x in all.Select(m => (m, a: Sum(m.Original.Code, m.Original.Lines), b: Sum(m.Ordinary, m.OrdinaryLines), c: m.Scene == null ? -1 : Sum(m.Scene, m.SceneLines))).OrderByDescending(x => x.a - (x.c < 0 ? x.b : x.c)).Take(60))
                o.Append("| " + Plain(x.m.Name) + " | " + Size(x.m.Original.Code) + " / " + Size(x.m.Ordinary) + " / " + (x.m.Scene == null ? "same" : Size(x.m.Scene).ToString()) + " | " + N(x.a) + " / " + N(x.b) + " / " + (x.c < 0 ? "same" : N(x.c)) + " | " + string.Join(", ", x.m.Notes.GroupBy(n => n.Kind).OrderByDescending(g => g.Count()).Take(4).Select(g => Words[g.Key] + " " + g.Count() + "x")) + " |\n");
            if (all.Count > 60) o.Append("\nand " + (all.Count - 60) + " programs with smaller gains.\n");

            Not(o, all, facts, Runs, set);
            string path = Path_; Directory.CreateDirectory(Path.GetDirectoryName(path)); File.WriteAllText(path, o.ToString(), new UTF8Encoding(false)); Files.Clear();
            Debug.Log("[Optimizer] report: what is slow and what was optimized is in " + Path.GetFullPath(path).Replace('\\', '/'));
        }

        private static void Slow(StringBuilder o, List<SceneBuild.Made> all, List<Counted> counts, Dictionary<Counted, Spot> found, Dictionary<string, SceneBuild.Made> byProgram, string about)
        {
            o.Append("## What is slow\n\n");
            foreach (var w in counts.GroupBy(c => c.Window))
            {
                double sum = w.Sum(c => c.Ns) / 1000; o.Append("### " + w.Key + ": " + N(sum, "0") + " us a frame (counted)\n\n| Program | us a frame | Share |\n|---|---|---|\n"); var programs = w.GroupBy(c => c.Program).Select(g => (g, ns: g.Sum(c => c.Ns))).OrderByDescending(g => g.ns).ToList();
                foreach (var p in programs.Take(12)) o.Append("| " + Plain(p.g.Key) + " | " + N(p.ns / 1000) + " | " + N(p.ns / 10 / sum, "0") + " % |\n"); o.Append("\nTheir dearest lines:\n\n| Program | Where | us a frame | Runs a frame | Line |\n|---|---|---|---|---|\n");
                foreach (var p in programs.Take(6)) foreach (Counted c in p.g.OrderByDescending(c => c.Ns).Take(5)) o.Append("| " + Plain(c.Program) + " | " + (found.TryGetValue(c, out Spot s) ? Link(s.File, s.Line) : c.File + ":" + c.Line + " (changed since)") + " | " + N(c.Ns / 1000) + " | " + N(c.Runs, "0.#") + " | " + Code(c.Text) + " |\n"); o.Append('\n');
            }
            o.Append((counts.Count > 0 ? "### Programs without a count, and rare events" : "### Dear events") + " (estimated)\n\nThe price of a method's own lines if each instruction runs once. Loops cost this for every turn, and most methods leave early, so take it as a hint where to look.\n\n| Program | Method | One pass, us | Its dearest line |\n|---|---|---|---|\n");
            var known = new HashSet<string>(counts.Select(c => c.Program)); var rows = new List<(double ns, string text)>();
            foreach (SceneBuild.Made m in all)
            {
                if (known.Contains(m.Name)) continue;
                foreach (var g in Lines(m.Scene ?? m.Ordinary, m.Scene != null ? m.SceneLines : m.OrdinaryLines).GroupBy(l => l.Key.Method)) { double ns = g.Sum(l => l.Value); var top = g.OrderByDescending(l => l.Value).First(); rows.Add((ns, "| " + Plain(m.Name) + " | " + g.Key + " | " + N(ns / 1000) + " | " + Link(top.Key.File, top.Key.Line) + " " + Code(Text(top.Key.File, top.Key.Line)) + " |\n")); }
            }
            foreach (var r in rows.OrderByDescending(r => r.ns).Take(25)) o.Append(r.text); o.Append('\n');
        }

        private static void Not(StringBuilder o, List<SceneBuild.Made> all, SceneFacts facts, Func<string, Spot, double> runs, OptimizerSettings set)
        {
            o.Append("\n## What was not optimized, and why\n\n"); bool any = false;
            foreach (SceneBuild.Made m in all.Where(m => m.Not != null)) { o.Append("- **" + Plain(m.Name) + "** keeps its ordinary program: " + m.Not.Split('\n')[0] + "\n"); any = true; }
            if (facts?.Open != null) { o.Append("- **All fields:** " + facts.Open + ". As long as it is not certain which fields that writes, none counts as fixed.\n"); any = true; }
            if (facts != null && facts.Refused.Count > 0)
            {
                // only fields whose length or null test is asked for in the code: the others would gain next to nothing
                var rows = new List<(double worth, string text)>();
                foreach (var r in facts.Refused)
                {
                    SceneBuild.Made m = all.First(x => x.Name == r.program); double worth = 0, frame = 0; List<AssemblyInstruction> code = m.Ordinary;
                    for (int i = 0; i + 1 < code.Count; i++)
                        if (code[i] is PushInstruction p && p.PushValue.UniqueID == r.field)
                        {
                            int j = i + 1; while (j < code.Count && code[j] is PushInstruction) j++; if (j >= code.Count || !(code[j] is ExternInstruction x)) continue; string sig = x.Extern.ExternSignature; if (!sig.Contains("__get_Length__") && !sig.StartsWith("SystemObject.__op_", StringComparison.Ordinal)) continue;
                            double ns = Extern(sig); worth += ns; var a = Where(m, code[j].InstructionAddress); double n = runs(m.Name, a); if (n > 0) frame += n * ns / 1000;
                        }
                    if (worth > 0) rows.Add((frame * 1e6 + worth, "| " + Plain(r.program) + "." + r.field + " | " + r.why + " | " + N(worth, "0") + " | " + (frame > 0 ? N(frame, "0.00") : "not counted") + " |\n"));
                }
                if (rows.Count > 0) { any = true; o.Append("\n### Arrays that could have been fixed\n\n| Field | Why not | All its length and null tests once, ns | us a frame |\n|---|---|---|---|\n"); foreach (var r in rows.OrderByDescending(r => r.worth).Take(30)) o.Append(r.text); }
            }
            var asks = new Dictionary<(SceneBuild.Made, Spot), (double ns, string what)>();
            foreach (SceneBuild.Made m in all) foreach (AssemblyInstruction i in m.Scene ?? m.Ordinary)
            {
                if (!(i is ExternInstruction x)) continue; string sig = x.Extern.ExternSignature, what = sig.StartsWith("UnityEngineObject.__op_", StringComparison.Ordinal) ? "is it there?" : sig.Contains(".__get_transform__") ? ".transform" : sig.Contains(".__get_gameObject__") ? ".gameObject" : null; if (what == null) continue;
                Spot a = Where(m, i.InstructionAddress, m.Scene != null); asks.TryGetValue((m, a), out var was); asks[(m, a)] = (was.ns + Extern(sig), was.what == null || was.what.Contains(what) ? was.what ?? what : was.what + ", " + what);
            }
            var dear = asks.Select(a => (a.Key.Item1, a.Key.Item2, a.Value.ns, a.Value.what, frame: Math.Max(0, runs(a.Key.Item1.Name, a.Key.Item2)) * a.Value.ns / 1000)).Where(a => a.frame > 0.05).OrderByDescending(a => a.frame).ToList();
            if (dear.Count > 0)
            {
                any = true; o.Append("\n### Asking Unity objects\n\nAn object can be destroyed at any time, so the optimizer may not decide these for you. Where you know that it stays, keep the answer: a bool or a Transform that is set once in `Start`.\n\n| Program | Where | Asked | us a frame | Line |\n|---|---|---|---|---|\n");
                foreach (var a in dear.Take(25)) o.Append("| " + Plain(a.Item1.Name) + " | " + Link(a.Item2.File, a.Item2.Line) + " | " + a.what + " | " + N(a.frame, "0.00") + " | " + Code(Text(a.Item2.File, a.Item2.Line)) + " |\n");
            }
            if (!any) o.Append("Nothing worth a line.\n");
        }

        private static Spot Where(SceneBuild.Made m, uint address, bool scene = false)
        {
            List<MethodDebugInfo> l = scene ? m.SceneLines : m.OrdinaryLines; if (l != null) foreach (MethodDebugInfo d in l) { if (address < d.methodStartAddress || address >= d.methodEndAddress) continue; int line = 0; if (d.debugMarkers != null) foreach (MethodDebugMarker k in d.debugMarkers) { if (k.startInstruction > (int)address) break; line = k.startLine + 1; } return new Spot { File = d.containingFilePath, Line = line, Method = d.methodName }; }
            return default;
        }
    }
}
