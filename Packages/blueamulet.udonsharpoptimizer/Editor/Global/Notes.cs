using System;
using System.Collections.Generic;

namespace UdonSharpOptimizer.Global
{
    /// <summary>What was done to a program, for the report.</summary>
    internal enum Kind : byte { Setting, Length, NullTest, KnownTest, Repeated, Constant, Inlined, WrittenOut, Vector, Text, Bulk, Table, BeforeLoop, OneSide }

    internal struct Note { public Kind Kind; public uint Origin; public float Saved; public string About; }

    /// <summary>Prices of the VM in the desktop client, in ns (REPORT.md; medians of the client probe). The same rules as LabTools/cost.py.</summary>
    internal static class Price
    {
        public const float Push = 1.5f, Branch = 19f, Jump = 2f, Indirect = 12f;
        private static readonly HashSet<string> Numbers = new HashSet<string> { "SystemSingle", "SystemDouble", "SystemInt32", "SystemUInt32", "SystemInt16", "SystemUInt16", "SystemByte", "SystemSByte", "SystemChar", "SystemInt64", "SystemUInt64" };
        private static readonly string[] Objects = { "UnityEngineTransform", "UnityEngineGameObject", "UnityEngineComponent", "UnityEngineRenderer", "UnityEngineMeshRenderer", "UnityEngineMaterial", "UnityEngineAudioSource", "UnityEngineObject", "UnityEngineBehaviour", "UnityEngineCollider", "UnityEngineLight", "UnityEngineParticleSystem", "UnityEngineAnimator", "UnityEngineRigidbody", "UnityEngineCamera", "UnityEngineLineRenderer", "UnityEngineSkinnedMeshRenderer", "TMPro", "UnityEngineUI", "UnityEngineMeshFilter", "UnityEngineTrailRenderer", "UnityEngineRectTransform", "UnityEngineTexture", "UnityEngineRenderTexture" };

        public static float Of(Program p, Op op)
        {
            if (op.Kind == OpKind.Call) return Push + 2 * Jump + Indirect;
            if (op.Kind == OpKind.Copy) return 2 * Push + Copy(p.Slots[op.A[1]].Type);
            return Extern(op.X.Module, op.X.Name, op.X.Signature, op.A.Length);
        }
        public static float Copy(string t) => Numbers.Contains(t) ? 13 : t == "SystemBoolean" || t == "SystemString" ? 17 : t == "UnityEngineVector3" || t == "UnityEngineVector2" || t == "UnityEngineVector4" || t == "UnityEngineQuaternion" || t == "UnityEngineColor" ? 84 : 66;
        public static float Extern(string module, string name, string signature, int arguments) => 32 + (17 + Push) * Math.Max(1, arguments) + Extra(module, name, signature);
        private static float Extra(string m, string name, string sig)
        {
            if (name == "get_transform") return 280; if (name == "get_gameObject") return 250;
            if (m == "UnityEngineObject" && name == "op_Implicit") return 105; if (m == "UnityEngineObject" && name.StartsWith("op_", StringComparison.Ordinal)) return 160;
            if (m == "VRCSDKBaseUtilities" || m == "SystemObject") return 150;
            if (name == "GetProgramVariable") return 145; if (name == "SetProgramVariable") return 230; if (name.StartsWith("SendCustomEvent", StringComparison.Ordinal)) return 190; if (name.StartsWith("GetComponent", StringComparison.Ordinal)) return 315;
            if (m == "SystemArray") return 45; if (m == "SystemObjectArray") return 35;
            foreach (string o in Objects) if (m.StartsWith(o, StringComparison.Ordinal)) return 175;
            if (m == "SystemString") return sig.Contains("SystemObject") ? 200 : 30; if (name == "ToString") return m == "SystemInt32" ? 40 : 270;
            if (m.StartsWith("VRC", StringComparison.Ordinal) && m.Contains("PlayerApi")) return 60; if (m == "UnityEngineMatrix4x4") return 20; if (name == "Euler" || name == "TRS") return 25; return 0;
        }
    }
}
