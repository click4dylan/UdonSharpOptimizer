/*
 * Unofficial UdonSharp Optimizer
 * Written by BlueAmulet
 */

using System;
using System.IO;
using UnityEditor;
using UnityEngine;

#pragma warning disable IDE0029 // Use coalesce expression
#pragma warning disable RCS1084 // Use coalesce expression instead of conditional expression

namespace UdonSharpOptimizer
{
    // Optimizer Settings
    // Kept in ProjectSettings, so that it is found wherever the package is installed and is not overwritten when the package is updated
    [FilePath(OptimizerSettings.Kept, FilePathAttribute.Location.ProjectFolder)]
    internal sealed class OptimizerSettings : ScriptableSingleton<OptimizerSettings>
    {
        [Tooltip("Enable or disable the optimizer entirely")]
        public bool EnableOptimizer = true;

        [Tooltip("Programs that are compiled without the optimizer: class names, with or without namespace; a * at the end stands for any ending")]
        public string[] ExcludedPrograms = Array.Empty<string>();

        [Tooltip("Names of scene objects whose programs that UdonSharp did not make write only variables of objects below them (a benchmark, a self-contained tool). Without this, one program that writes variables by name stops the scene pass for the whole scene")]
        public string[] SelfContainedObjects = Array.Empty<string>();

        /// <summary>Is this object, or one above it, said to keep to itself?</summary>
        internal bool KeepsToItself(Transform t)
        {
            if (SelfContainedObjects != null) for (; t != null; t = t.parent) if (Array.IndexOf(SelfContainedObjects, t.name) >= 0) return true;
            return false;
        }

        /// <summary>Is this class to stay as UdonSharp made it?</summary>
        internal bool Excludes(string type)
        {
            if (ExcludedPrograms == null || string.IsNullOrEmpty(type)) return false; string plain = type.Substring(type.LastIndexOf('.') + 1);
            foreach (string e in ExcludedPrograms)
            {
                if (string.IsNullOrWhiteSpace(e)) continue; string n = e.Trim();
                if (n.EndsWith("*", StringComparison.Ordinal)) { n = n.Substring(0, n.Length - 1); if (type.StartsWith(n, StringComparison.Ordinal) || plain.StartsWith(n, StringComparison.Ordinal)) return true; }
                else if (type == n || plain == n) return true;
            }
            return false;
        }

        [Tooltip("Targets COPY+PUSH")]
        public bool CopyAndLoad = true;
        [Tooltip("Targets COPY+JUMP_IF_FALSE")]
        public bool CopyAndTest = true;
        [Tooltip("Targets EXTERN+COPY")]
        public bool StoreAndCopy = true;
        [Tooltip("Targets COPY+COPY")]
        public bool DoubleCopy = true;
        [Tooltip("Targets Unread COPY (Cow dirty)")]
        public bool CleanUnreadCopy = true;
        [Tooltip("Simplify JUMP => JUMP")]
        public bool DirectJump = true;
        [Tooltip("Performs Tail Call Optimization")]
        public bool EnableTCO = true;
        [Tooltip("Reduce amount of temporary variables")]
        public bool EnableVariableReduction = true;
        [Tooltip("Map variables to same variable in different blocks")]
        public bool EnableBlockReduction = true;
        [Tooltip("Map Store+Load variables to same variable")]
        public bool EnableStoreLoad = true;
        [Tooltip("Fix extra __this_ variables")]
        public bool EnableThisBugFix = true;

        [Header("Whole-program optimizer (replaces the passes above for every program it understands)")]
        [Tooltip("Works on the control flow graph of the whole program. Off: only the passes above")]
        public bool GlobalOptimizer = true;
        [Tooltip("Copies and constants are read at their source; outcomes known on the way in skip the branch")]
        public bool GlobalPropagate = true;
        [Tooltip("A result that is already there is not worked out again")]
        public bool GlobalReuse = true;
        [Tooltip("Work on constants is done at compile time, bit for bit the same")]
        public bool GlobalFold = true;
        [Tooltip("The same operation on x, y and z becomes one on the vector, where the bits are the same")]
        public bool GlobalPack = true;
        [Tooltip("Comparisons of bytes, shorts and chars are done without converting them to int first")]
        public bool GlobalCompare = true;
        [Tooltip("Chains of + on strings become one call; plain string.Format becomes a concatenation")]
        public bool GlobalStrings = true;
        [Tooltip("Vector2 and Vector3 are copied by an extern instead of COPY: no garbage (24 to 32 bytes a copy), but about 20 ns slower in the VRChat client; faster only in the editor")]
        public bool GlobalStructCopy = false;
        [Tooltip("&&, || and ! jump directly, without a bool in between")]
        public bool GlobalBranches = true;
        [Tooltip("A reference is read where its base type is wanted, without a copy in a variable of that type")]
        public bool GlobalUpcast = true;
        [Tooltip("Removes results that nobody reads")]
        public bool GlobalDeadCode = true;
        [Tooltip("Puts the code of small methods, and of methods called from one place, in place of the call")]
        public bool GlobalInline = true;
        [Tooltip("Largest method (in operations) that is copied to several callers")]
        public int GlobalInlineSize = 100;
        [Tooltip("How much a program may grow by that, in percent")]
        public int GlobalInlineGrowth = 150;
        [Tooltip("Work that is the same in every turn of a loop is done before it")]
        public bool GlobalLoops = true;
        [Tooltip("What only one side of an if needs is worked out on that side")]
        public bool GlobalSink = true;
        [Tooltip("Loops with a small fixed number of turns are written out: no counter, no test")]
        public bool GlobalUnroll = true;
        [Tooltip("Up to how many operations a loop may have when it is written out")]
        public int GlobalUnrollSize = 320;
        [Tooltip("Tests of whole numbers whose outcome follows from what the numbers can be (a counter from 0 on is never negative) are not made")]
        public bool GlobalRanges = true;
        [Tooltip("Loops that only copy or clear arrays become Array.Copy and Array.Clear after their first turn")]
        public bool GlobalBulk = true;
        [Tooltip("Long chains of else-if that compare one whole number with constants jump through a table")]
        public bool GlobalChains = true;
        [Tooltip("From how many cases on")]
        public int GlobalChainLength = 6;
        [Tooltip("Loops test at their end")]
        public bool GlobalLayout = true;
        [Tooltip("Passing variables of a type share a place on the heap")]
        public bool GlobalShare = true;
        [Tooltip("The variables used most lie next to each other")]
        public bool GlobalOrder = false;
        [Tooltip("With Global Order: in the order in which the events of every frame first use them, instead of by how often")]
        public bool GlobalOrderByUse = false;

        [Header("Compile time")]
        [Tooltip("Optimized programs are kept in Library/UdonOptimizerCache and taken from there as long as nothing that they were made from has changed")]
        public bool GlobalCache = true;
        [Tooltip("UdonSharp puts the methods of a program in the order in which its threads happened to find them, so the same source gives another program each time. On: always the same order, by name")]
        public bool GlobalSteady = true;
        [Tooltip("UdonSharp marks an internal property that another script uses as an entry point only while it writes that other script out. If the property's own program was written out before, the entry is missing and the call does nothing. On: it is marked when it is first seen, before any program is written out")]
        public bool FixLostExports = true;
        [Tooltip("For developers: every kept program is made anew all the same and compared. No time is saved then")]
        public bool GlobalCacheCheck = false;

        [Header("Upload")]
        [Tooltip("Before an upload the programs are optimized once more with the values of the scene that is built. Only the copy in the build gets them; scene and project stay as they are")]
        public bool SceneOptimizer = false;
        [Tooltip("After every upload build: Logs/udon_optimizer_report.md, what is slow and what was optimized")]
        public bool WriteReport = false;
        [Tooltip("Counted runs for the report (made by the test tools), if there are any")]
        public string ReportCounts = "Logs/udon_counts.tsv";

        private const string Kept = "ProjectSettings/UdonSharpOptimizer.asset";
        private static OptimizerSettings _instance;

        public static OptimizerSettings Instance => _instance != null ? _instance : (_instance = Load());

        private static OptimizerSettings Load()
        {
            bool fresh = !File.Exists(Kept);
            OptimizerSettings s = instance;
            if (fresh) TakeOver(s);
            // a singleton is read-only in the inspector unless said otherwise
            s.hideFlags = HideFlags.HideAndDontSave & ~HideFlags.NotEditable;
            return s;
        }

        /// <summary>The settings were an asset beside this script until 2026: take over what was chosen there, once.</summary>
        private static void TakeOver(OptimizerSettings s)
        {
            string[] found = AssetDatabase.FindAssets("t:" + nameof(OptimizerSettings));
            foreach (string guid in found)
            {
                var old = AssetDatabase.LoadAssetAtPath<OptimizerSettings>(AssetDatabase.GUIDToAssetPath(guid));
                if (old == null) continue;
                EditorUtility.CopySerialized(old, s);
                s.Save(true);
                return;
            }
            // one is there but cannot be read yet: nothing is written, so that it is tried again
            if (found.Length == 0) s.Save(true);
        }

        /// <summary>Writes what was changed.</summary>
        internal void Keep() => Save(true);
    }
}