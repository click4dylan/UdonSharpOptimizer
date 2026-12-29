using HarmonyLib;
using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using UdonSharp.Compiler;
using UdonSharp.Compiler.Assembly;
using UdonSharp.Compiler.Emit;
using UnityEngine;

namespace UdonSharpOptimizer.Global
{
    /// <summary>What the last compile did with every program, kept in a small file so that the report can be opened at any time without compiling.</summary>
    internal static class Compiled
    {
        internal const string Folder = "Library/UdonOptimizerReport"; private const string Programs = Folder + "/compile.tsv", Times = Folder + "/compiles.tsv";
        internal sealed class Row { public string Name, Not = "", What = ""; public int Before, After; }
        private static ConcurrentBag<Row> now = new ConcurrentBag<Row>();
        private static readonly AccessTools.FieldRef<object, List<AssemblyInstruction>> Instructions = AccessTools.FieldRefAccess<List<AssemblyInstruction>>(typeof(AssemblyModule), "_instructions");

        internal static void Begin() { now = new ConcurrentBag<Row>(); }
        internal static int Size(EmitContext c) { int n = 0; foreach (AssemblyInstruction i in Instructions(c.Module)) if (i.Size > 0) n++; return n; }
        internal static void Add(EmitContext c, int before, string not, List<Note> notes)
        {
            var kinds = notes == null ? "" : string.Join(" ", notes.GroupBy(n => n.Kind).OrderByDescending(g => g.Count()).Select(g => g.Key + "=" + g.Count()));
            now.Add(new Row { Name = c.EmitType.ToString(), Before = before, After = Size(c), Not = (not ?? "").Replace('\t', ' ').Split('\n')[0].Trim(), What = kinds });
        }

        internal static void End(int hits, int misses)
        {
            try
            {
                Row[] rows = now.OrderBy(r => r.Name, StringComparer.Ordinal).ToArray(); if (rows.Length == 0) return; Directory.CreateDirectory(Folder);
                File.WriteAllLines(Programs, rows.Select(r => string.Join("\t", r.Name, r.Before, r.After, r.Not, r.What)));
                double seconds = 0; try { object job = AccessTools.Property(typeof(UdonSharpCompilerV1), "CurrentJob").GetValue(null); seconds = ((System.Diagnostics.Stopwatch)AccessTools.Property(job.GetType(), "CompileTimer").GetValue(job)).Elapsed.TotalSeconds; } catch (Exception) { }
                var times = File.Exists(Times) ? File.ReadAllLines(Times).ToList() : new List<string>(); times.Add(string.Join("\t", DateTime.Now.ToString("yyyy-MM-dd HH:mm", CultureInfo.InvariantCulture), seconds.ToString("F0", CultureInfo.InvariantCulture), hits, misses, rows.Length)); File.WriteAllLines(Times, times.Skip(Math.Max(0, times.Count - 12)));
            }
            catch (Exception x) when (x is IOException || x is UnauthorizedAccessException) { Debug.Log("[Optimizer] the notes for the report could not be written: " + x.Message); }
        }

        internal static Row[] Read() => !File.Exists(Programs) ? new Row[0] : File.ReadAllLines(Programs).Select(l => l.Split('\t')).Where(p => p.Length >= 5).Select(p => new Row { Name = p[0], Before = int.Parse(p[1]), After = int.Parse(p[2]), Not = p[3], What = p[4] }).ToArray();
        internal static string[][] ReadTimes() => !File.Exists(Times) ? new string[0][] : File.ReadAllLines(Times).Select(l => l.Split('\t')).Where(p => p.Length >= 5).ToArray();
    }
}
