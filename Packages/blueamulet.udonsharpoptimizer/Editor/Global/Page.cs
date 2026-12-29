using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.RegularExpressions;
using UnityEditor;
using UnityEngine;

namespace UdonSharpOptimizer.Global
{
    /// <summary>The report behind the menu button: one page that opens in the browser. It only reads what the last compile and the last measuring left behind; it compiles nothing and changes nothing.</summary>
    internal static class Page
    {
        internal const string File_ = "Logs/udon_report.html"; private const string Join = "Logs/join-perf-run.txt";

        [MenuItem("Tools/UdonSharp Optimizer/Report", false, 200)] internal static void Open()
        {
            string path = Path.GetFullPath(File_); Directory.CreateDirectory(Path.GetDirectoryName(path)); File.WriteAllText(path, Make(), new UTF8Encoding(false)); Debug.Log("[Optimizer] the report is in " + path.Replace('\\', '/')); if (!Application.isBatchMode) Application.OpenURL(new Uri(path).AbsoluteUri);
        }
        [MenuItem("Tools/UdonSharp Optimizer/Measure Again (about a minute)", false, 201)] internal static void MeasureAgain() => Measure.Start();

        private sealed class Cost { public string Name, Events = ""; public int Copies; public double Ms, Calls = -1; public string File, Text; public int Line; public double Runs, Share; }

        private static readonly CultureInfo C = CultureInfo.InvariantCulture;
        private static string N(double v, string f = "0.00") => v.ToString(f, C);
        private static string H(string s) => (s ?? "").Replace("&", "&amp;").Replace("<", "&lt;").Replace(">", "&gt;").Replace("\"", "&quot;");
        private static string Short(string program) => program.Substring(program.LastIndexOf('.') + 1);
        private static string Many(int n, string one, string more) => n.ToString("N0", C) + " " + (n == 1 ? one : more);
        private static readonly Dictionary<string, string> Events = new Dictionary<string, string> { { "_update", "Update" }, { "_lateUpdate", "LateUpdate" }, { "_postLateUpdate", "PostLateUpdate" }, { "_fixedUpdate", "FixedUpdate" }, { "_onPlayerTriggerStay", "standing in a trigger" }, { "_onRenderObject", "OnRenderObject" }, { "_onAnimatorMove", "OnAnimatorMove" } };
        private static string Event(string e) => Events.TryGetValue(e, out string w) ? w : Regex.Replace(e, @"^_*(\d+_)?_*", "");

        /// <summary>The newer one of: what the second button measured, and the join run of the performance tests.</summary>
        private static List<Cost> Costs(out string how, out string when)
        {
            var o = new List<Cost>(); how = when = null; string mine = Measure.File_; bool a = File.Exists(mine), b = File.Exists(Join); if (!a && !b) return o;
            if (a && (!b || File.GetLastWriteTime(mine) >= File.GetLastWriteTime(Join)))
            {
                foreach (string[] p in File.ReadAllLines(mine).Select(l => l.Split('\t')))
                {
                    if (p[0] == "H" && p.Length >= 7) { when = p[1]; how = "Measured in play mode in the scene " + H(p[2]) + ", standing where you spawn, over " + p[3] + " frames (" + p[4] + " seconds) with a clock around every script; then the lines were counted over " + p[5] + " frames. Build target: " + H(p[6]) + "."; }
                    else if (p[0] == "P" && p.Length >= 6) { var e = p[5].Split(new[] { ' ' }, StringSplitOptions.RemoveEmptyEntries).Select(x => x.Split('=')).Where(x => x.Length == 2).Select(x => (name: Event(x[0]), ms: double.Parse(x[1], C))).ToArray(); o.Add(new Cost { Name = p[1], Copies = int.Parse(p[2]), Ms = double.Parse(p[3], C), Calls = double.Parse(p[4], C), Events = Words(e) }); }
                    else if (p[0] == "L" && p.Length >= 7) { Cost c = o.LastOrDefault(x => x.Name == p[1]); if (c == null || c.File != null) continue; c.File = p[2]; c.Line = int.Parse(p[3]); c.Runs = double.Parse(p[4], C); c.Share = double.Parse(p[5], C); c.Text = p[6]; }
                }
                return o;
            }
            when = File.GetLastWriteTime(Join).ToString("yyyy-MM-dd HH:mm", C); how = "Measured by the performance test \"join run\" in play mode just after joining, nobody fishing: every script's events timed 120 times. The lines were not counted in it, so the reason only says how often a script runs; \"Measure Again\" in the menu gives the lines too."; bool on = false; var by = new Dictionary<string, (int copies, List<(string, double)> e)>();
            foreach (string l in File.ReadLines(Join))
            {
                if (l.StartsWith("## Udon per program", StringComparison.Ordinal)) { on = true; continue; } if (!on) continue; Match m = Regex.Match(l, @"^(.+)\.(\w+) x(\d+): ([\d.]+)$"); if (!m.Success) break;
                if (!by.TryGetValue(m.Groups[1].Value, out var v)) by[m.Groups[1].Value] = v = (0, new List<(string, double)>()); v.e.Add((m.Groups[2].Value, double.Parse(m.Groups[4].Value, C))); by[m.Groups[1].Value] = (Math.Max(v.copies, int.Parse(m.Groups[3].Value)), v.e);
            }
            foreach (var p in by) o.Add(new Cost { Name = p.Key, Copies = p.Value.copies, Ms = p.Value.e.Sum(e => e.Item2), Events = Words(p.Value.e.OrderByDescending(e => e.Item2).ToArray()) }); return o;
        }
        /// <summary>"nearly all of it in Update" or "Update 60 %, LateUpdate 38 %"</summary>
        private static string Words((string name, double ms)[] e)
        {
            double sum = e.Sum(x => x.ms); if (e.Length == 0 || sum <= 0) return ""; if (e[0].ms > 0.9 * sum) return "nearly all of it in " + e[0].name; return string.Join(", ", e.Where(x => x.ms > 0.08 * sum).Take(3).Select(x => x.name + " " + N(100 * x.ms / sum, "0") + " %"));
        }
        private static string Why(Cost c)
        {
            var o = new List<string>(); if (c.Copies > 1) o.Add(c.Copies + " copies run, " + N(1000 * c.Ms / c.Copies, "0") + " millionths of a second each"); if (c.Events.Length > 0) o.Add(c.Events);
            string s = string.Join("; ", o); if (s.Length > 0) s = char.ToUpperInvariant(s[0]) + s.Substring(1) + ".";
            if (c.File != null) s += " " + N(c.Share, "0") + " % goes into " + H(Path.GetFileName(c.File)) + " line " + c.Line + ", run " + (c.Runs >= 10 ? N(c.Runs, "0") : N(c.Runs, "0.#")) + " times a frame: <code>" + H(c.Text.Length > 130 ? c.Text.Substring(0, 127) + "..." : c.Text) + "</code>"; return s;
        }

        private static readonly Dictionary<string, string> Kinds = new Dictionary<string, string>
        {
            { nameof(Kind.KnownTest), "tests with a known answer removed" }, { nameof(Kind.Repeated), "repeated work removed" }, { nameof(Kind.Constant), "values worked out in advance" }, { nameof(Kind.Inlined), "calls replaced by the method itself" }, { nameof(Kind.WrittenOut), "short loops written out" },
            { nameof(Kind.Vector), "x, y and z handled together" }, { nameof(Kind.Text), "text put together in fewer steps" }, { nameof(Kind.Bulk), "arrays copied or cleared in one go" }, { nameof(Kind.Table), "long if chains turned into a table" }, { nameof(Kind.BeforeLoop), "work moved out of loops" }, { nameof(Kind.OneSide), "work done only where it is needed" },
            { nameof(Kind.Setting), "fixed settings built in" }, { nameof(Kind.Length), "array lengths known" }, { nameof(Kind.NullTest), "\"is it there\" tests removed" },
        };
        private static IEnumerable<(string kind, int n)> What(string s) => s.Split(new[] { ' ' }, StringSplitOptions.RemoveEmptyEntries).Select(x => x.Split('=')).Where(x => x.Length == 2).Select(x => (Kinds.TryGetValue(x[0], out string w) ? w : x[0], int.Parse(x[1], C)));

        internal static string Make()
        {
            List<Cost> costs = Costs(out string how, out string when).OrderByDescending(c => c.Ms).ToList(); Compiled.Row[] rows = Compiled.Read(); string[][] times = Compiled.ReadTimes(); OptimizerSettings set = OptimizerSettings.Instance; var o = new StringBuilder();
            o.Append("<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width\"><title>Udon report</title>\n<style>:root{color-scheme:light dark}body{font:16px/1.5 system-ui,sans-serif;max-width:1050px;margin:2rem auto;padding:0 1rem}h1{margin-bottom:0}h2{margin-top:2.5rem;border-bottom:1px solid #8886}table{border-collapse:collapse;width:100%}th,td{text-align:left;vertical-align:top;padding:.4rem .7rem .4rem 0;border-bottom:1px solid #8883}td.n,th.n{text-align:right;white-space:nowrap;font-variant-numeric:tabular-nums}code{font:13px/1.4 ui-monospace,Consolas,monospace;overflow-wrap:anywhere;opacity:.85}.s{opacity:.75}summary{cursor:pointer;margin:1rem 0}</style></head><body>\n");
            o.Append("<h1>Udon report</h1><p class=\"s\">" + DateTime.Now.ToString("yyyy-MM-dd HH:mm", C) + ", " + H(Application.productName) + "</p>\n");

            o.Append("<h2>The 20 scripts that cost most per frame</h2>\n");
            if (costs.Count == 0) o.Append("<p>Nothing has been measured in this project yet. Open the world's scene and choose <b>Tools, UdonSharp Optimizer, Measure Again</b>; it takes about a minute.</p>\n");
            else
            {
                double sum = costs.Sum(c => c.Ms); o.Append("<p>All scripts together: <b>" + N(sum) + " milliseconds a frame</b>. Measured on " + H(when) + ".</p><p class=\"s\">" + how + " The times are from this PC in the editor. A Quest needs several times as long, but mostly in the same order.</p>\n<table><tr><th class=\"n\">#</th><th>Script</th><th class=\"n\">ms a frame</th><th class=\"n\">Share</th><th>Why</th></tr>\n");
                for (int k = 0; k < Math.Min(20, costs.Count); k++) { Cost c = costs[k]; o.Append("<tr><td class=\"n\">" + (k + 1) + "</td><td><b>" + H(c.Name) + "</b></td><td class=\"n\">" + N(c.Ms, "0.000") + "</td><td class=\"n\">" + N(100 * c.Ms / sum, "0") + " %</td><td>" + Why(c) + "</td></tr>\n"); }
                o.Append("</table>\n"); if (costs.Count > 20) o.Append("<p class=\"s\">The other " + Many(costs.Count - 20, "script needs ", "scripts together need ") + N(costs.Skip(20).Sum(c => c.Ms)) + " ms.</p>\n");
            }

            o.Append("<h2>What the optimizer changed</h2>\n"); Compiled.Row[] done = rows.Where(r => r.Not.Length == 0).ToArray();
            if (!set.EnableOptimizer) o.Append("<p><b>The optimizer is switched off in its settings.</b></p>\n");
            if (rows.Length == 0) o.Append("<p>There is no compile to report on yet. It is noted the next time that the scripts compile.</p>\n");
            else
            {
                int a = done.Sum(r => r.Before), b = done.Sum(r => r.After); var kinds = done.SelectMany(r => What(r.What)).GroupBy(x => x.kind).Select(g => (g.Key, n: g.Sum(x => x.n))).OrderByDescending(x => x.n).ToArray();
                o.Append("<p><b>" + done.Length + " of " + Many(rows.Length, "script", "scripts") + "</b> were optimized. Together they had " + a.ToString("N0", C) + " instructions before and have " + b.ToString("N0", C) + " now.</p>\n"); if (b > a) o.Append("<p>They got longer on purpose. Small methods and short loops are written out where they are used, so fewer instructions <i>run</i>, although more are stored.</p>\n");
                if (kinds.Length > 0) o.Append("<p>What was done most:</p><ul>" + string.Concat(kinds.Take(8).Select(k => "<li>" + H(k.Key) + ": " + Many(k.n, "place", "places") + "</li>")) + "</ul>\n");
                string Table(IEnumerable<Compiled.Row> r) => "<table><tr><th>Script</th><th class=\"n\">Instructions before</th><th class=\"n\">Now</th><th>Done most</th></tr>\n" + string.Concat(r.Select(x => "<tr><td>" + H(Short(x.Name)) + "</td><td class=\"n\">" + x.Before.ToString("N0", C) + "</td><td class=\"n\">" + x.After.ToString("N0", C) + "</td><td>" + H(string.Join(", ", What(x.What).Take(3).Select(w => w.kind + " (" + w.n + ")"))) + "</td></tr>\n")) + "</table>\n";
                var top = costs.Take(20).Select(c => done.FirstOrDefault(r => Short(r.Name) == c.Name)).Where(r => r != null).Distinct().ToArray(); if (top.Length > 0) o.Append("<h3>The expensive scripts from above</h3>\n" + Table(top)); o.Append("<details><summary>All " + Many(done.Length, "script", "scripts") + "</summary>\n" + Table(done.OrderBy(r => Short(r.Name), StringComparer.OrdinalIgnoreCase)) + "</details>\n");
            }

            o.Append("<h2>What it left alone, and why</h2>\n"); var left = rows.Where(r => r.Not.Length > 0).GroupBy(r => r.Not).OrderByDescending(g => g.Count()).ToArray();
            if (rows.Length > 0 && left.Length == 0) o.Append("<p>Nothing.</p>\n"); foreach (var g in left) o.Append("<p><b>" + H(string.Join(", ", g.Select(r => Short(r.Name)))) + "</b><br>" + H(g.Key) + "</p>\n");
            if (costs.Count > 0 && rows.Length > 0) { string[] foreign = costs.Where(c => rows.All(r => Short(r.Name) != c.Name)).Select(c => c.Name).ToArray(); if (foreign.Length > 0) o.Append("<p><b>" + H(string.Join(", ", foreign.Take(30))) + "</b><br>Measured, but not from the last compile here: ready-made programs, or scripts of a graph. The optimizer never sees them.</p>\n"); }
            o.Append("<p>In every script it also leaves whatever another script or Unity could change at any moment, for example whether an object still exists. Such answers must be asked for again each time.</p>\n");

            o.Append("<h2>Compile time and cache</h2>\n");
            if (times.Length == 0) o.Append("<p>No compile has been noted yet.</p>\n");
            else
            {
                string[] l = times[times.Length - 1]; o.Append("<p>The last compile, on " + H(l[0]) + ", took <b>" + Time(l[1]) + "</b>. " + (set.GlobalCache ? l[2] + " of " + l[4] + " scripts came ready from the cache, " + l[3] + " were made anew." : "The cache is switched off.") + "</p>\n");
                if (times.Length > 1) o.Append("<table><tr><th>When</th><th class=\"n\">Time</th><th class=\"n\">From the cache</th><th class=\"n\">Made anew</th></tr>\n" + string.Concat(times.Reverse().Take(8).Select(t => "<tr><td>" + H(t[0]) + "</td><td class=\"n\">" + Time(t[1]) + "</td><td class=\"n\">" + t[2] + "</td><td class=\"n\">" + t[3] + "</td></tr>\n")) + "</table>\n");
            }
            long size = 0; int kept = 0; if (Directory.Exists("Library/UdonOptimizerCache")) foreach (FileInfo f in new DirectoryInfo("Library/UdonOptimizerCache").GetFiles("*.bin")) { size += f.Length; kept++; }
            o.Append("<p class=\"s\">The cache holds " + Many(kept, "optimized script", "optimized scripts") + ", " + N(size / 1048576.0, "0.0") + " MB. It cleans itself up and may be deleted at any time (Library/UdonOptimizerCache).</p>\n</body></html>\n"); return o.ToString();
        }
        private static string Time(string seconds) { int s = int.Parse(seconds, C); return s >= 60 ? s / 60 + " min " + s % 60 + " s" : s + " s"; }
    }
}
