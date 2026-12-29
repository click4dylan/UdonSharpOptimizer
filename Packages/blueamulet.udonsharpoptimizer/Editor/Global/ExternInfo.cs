using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using VRC.Udon.ClientBindings;
using VRC.Udon.Common.Delegates;
using VRC.Udon.Common.Interfaces;

namespace UdonSharpOptimizer.Global
{
    /// <summary>What an extern does besides giving its result. Everything that is not known here is a Barrier.</summary>
    internal enum Fx : byte
    {
        Pure,          // the result depends on the arguments only and it cannot throw
        PureThrows,    // the same, but it may throw
        ReadArray,     // reads elements of an array that is given to it; may throw
        ReadFrame,     // reads something that stays the same until this event has ended (Time.time)
        ReadWorld,     // reads the scene; the same again as long as nothing writes to the scene
        ReadProgram,   // GetProgramVariable: the same again as long as no field of that name is written here and no other program runs
        ReadVolatile,  // reads something that may differ each time, or makes a new object; no other program runs
        WriteArray,    // writes elements of an array
        WriteWorld,    // changes the scene; no other program runs before it returns
        Barrier,       // may run other programs, this one among them, before it returns
    }

    internal sealed class ExternInfo
    {
        private static readonly ConcurrentDictionary<string, ExternInfo> Known = new ConcurrentDictionary<string, ExternInfo>();
        private static IUdonWrapper _wrapper;
        private static int _ids;

        public readonly string Signature, Module, Name, Ret;
        public readonly string[] Params;
        public readonly int Id, N;
        public readonly bool HasOut, Instance, Foldable, Commutative;
        public readonly Fx Fx;
        /// <summary>Arguments (by bit) that the extern may write to, the result not counted. Bit 0 for the instance of an unknown extern counts only if that is a struct.</summary>
        public readonly uint Writes;
        public readonly bool WritesInstanceIfStruct;
        /// <summary>The element module ("SystemSingleArray") for ReadArray and WriteArray, null for "any array".</summary>
        public readonly string Elements;
        public readonly UdonExternDelegate Call;

        /// <summary>It may write elements of an array it is given (RaycastNonAlloc, GetPositions ...) or of any array.</summary>
        public readonly bool WritesArrays;

        /// <summary>It may change where a Transform is. What else changes the scene (materials, sounds, lights, text) leaves places as they are.</summary>
        public readonly bool Moves;
        /// <summary>ReadWorld: it reads where something is. The other ones (is it there? is it active?) change only through a Barrier.</summary>
        public readonly bool Place;

        /// <summary>It reads or runs a clock. Work is neither moved over it nor saved because it was done on the other side: whoever measures wants to measure that work.</summary>
        public readonly bool Clock;

        public bool NoThrow => Fx == Fx.Pure;

        /// <summary>On the main thread, before programs are emitted in parallel.</summary>
        internal static void Init()
        {
            if (_wrapper == null) _wrapper = new UdonClientInterface().GetWrapper();
        }

        internal static ExternInfo Get(string signature) => Known.GetOrAdd(signature, s => new ExternInfo(s));

        private ExternInfo(string signature)
        {
            Signature = signature;
            Id = System.Threading.Interlocked.Increment(ref _ids);
            int dot = signature.IndexOf('.');
            Module = signature.Substring(0, dot);
            string[] parts = signature.Substring(dot + 3).Split(new[] { "__" }, StringSplitOptions.None);
            Name = parts[0];
            Ret = parts[parts.Length - 1];
            string plist = parts.Length > 2 ? parts[1] : "";
            Params = plist.Length == 0 ? Array.Empty<string>() : plist.Split('_');
            N = _wrapper.GetExternFunctionParameterCount(signature);
            Call = _wrapper.GetExternFunctionDelegate(signature);
            bool setter = Name.StartsWith("set_", StringComparison.Ordinal);
            HasOut = Ret != "SystemVoid" && !setter;
            if (setter && Ret != "SystemVoid") Params = new[] { Ret };
            bool generic = Ret == "T" || Ret == "TArray" || Array.IndexOf(Params, "T") >= 0 || Array.IndexOf(Params, "ListT") >= 0 || Array.IndexOf(Params, "TArray") >= 0;
            Instance = !generic && N - Params.Length - (HasOut ? 1 : 0) > 0;
            uint w = 0;
            if (generic) w = 0;
            else
                for (int k = 0; k < Params.Length; k++)
                    if (Params[k].EndsWith("Ref", StringComparison.Ordinal)) w |= 1u << (k + (Instance ? 1 : 0));
            Fx = Classify(out bool foldable, out bool mutates, out bool known, out string elements);
            // rules above go by kinds of things; a method or setter that nobody has looked at is not trusted because of its kind
            if (Fx != Fx.Barrier && !(Module.EndsWith("Array", StringComparison.Ordinal) && Module != "SystemArray") && !Name.StartsWith("get_", StringComparison.Ordinal) && !Name.StartsWith("op_", StringComparison.Ordinal) && !Name.StartsWith("GetComponent", StringComparison.Ordinal)
                && Name != "Equals" && Name != "GetHashCode" && Name != "GetType" && Name != "ToString" && Name != "GetInstanceID" && Name != "ctor" && !Reviewed.Has(Module, Name)) { Fx = Fx.Barrier; foldable = mutates = false; known = false; }
            Elements = elements;
            if (mutates && Instance) w |= 1;
            Writes = w;
            WritesInstanceIfStruct = Instance && !known;
            if ((w & ~1u) != 0 && Fx < Fx.WriteArray) Fx = Fx.ReadVolatile; // what it writes besides stays: Remove(key, out value) changes the dictionary
            Moves = Fx == Fx.Barrier || Fx == Fx.WriteWorld && !Still(Module);
            Place = Fx == Fx.ReadWorld && Module == "UnityEngineTransform";
            Clock = Module == "SystemDiagnosticsStopwatch" && Name != "ctor" || (Module == "SystemDateTime" || Module == "SystemDateTimeOffset") && (Name == "get_Now" || Name == "get_UtcNow") || Module == "UnityEngineTime" && Name.StartsWith("get_realtime", StringComparison.Ordinal)
                || Module == "SystemEnvironment" && Name.StartsWith("get_TickCount", StringComparison.Ordinal) || Module == "VRCSDKBaseNetworking" && (Name.StartsWith("GetServerTime", StringComparison.Ordinal) || Name == "GetNetworkDateTime" || Name == "get_SimulationTime");
            WritesArrays = Fx == Fx.WriteArray || Fx == Fx.Barrier;
            if (!WritesArrays && Fx != Fx.ReadArray && Fx != Fx.Pure && Fx != Fx.PureThrows && Name != "ctor") foreach (string s in Params) if (s.EndsWith("Array", StringComparison.Ordinal) && !(Module == "SystemString") && Module != "VRCSDKBaseVRCShader" || s.StartsWith("List", StringComparison.Ordinal) || s.Contains("Generic")) WritesArrays = true;
            Foldable = foldable && Fx == Fx.Pure && HasOut && w == 0;
            Commutative = Fx == Fx.Pure && N == 3 && (Module == "SystemInt32" || Module == "SystemUInt32" || Module == "SystemInt64" || Module == "SystemBoolean")
                && (Name == "op_Addition" || Name == "op_Multiplication" || Name == "op_LogicalAnd" || Name == "op_LogicalOr" || Name == "op_LogicalXor" || Name == "op_Equality" || Name == "op_Inequality");
        }

        private static readonly HashSet<string> Numbers = new HashSet<string> { "SystemSingle", "SystemDouble", "SystemInt32", "SystemUInt32", "SystemInt64", "SystemUInt64", "SystemInt16", "SystemUInt16", "SystemByte", "SystemSByte", "SystemChar" };
        private static readonly HashSet<string> Structs = new HashSet<string> { "UnityEngineVector2", "UnityEngineVector3", "UnityEngineVector4", "UnityEngineQuaternion", "UnityEngineColor", "UnityEngineColor32", "UnityEngineMatrix4x4", "UnityEngineBounds", "UnityEngineRect", "UnityEngineVector2Int", "UnityEngineVector3Int", "UnityEnginePlane", "UnityEngineRay" };
        // Setters and methods of these never run a program before they return
        private static readonly HashSet<string> Quiet = new HashSet<string> { "UnityEngineMaterial", "UnityEngineMaterialPropertyBlock", "UnityEngineRenderer", "UnityEngineMeshRenderer", "UnityEngineSkinnedMeshRenderer", "UnityEngineLineRenderer", "UnityEngineTrailRenderer", "UnityEngineMeshFilter", "UnityEngineMesh", "UnityEngineLight", "UnityEngineAudioSource", "UnityEngineRigidbody", "TMProTMP_Text", "TMProTextMeshPro", "TMProTextMeshProUGUI", "UnityEngineDebug", "SystemDiagnosticsStopwatch", "UnityEngineRandom" };
        private static readonly HashSet<string> TransformSet = new HashSet<string> { "set_position", "set_rotation", "set_localPosition", "set_localRotation", "set_localScale", "set_eulerAngles", "set_localEulerAngles", "set_forward", "set_up", "set_right", "SetPositionAndRotation", "SetLocalPositionAndRotation", "Translate", "Rotate", "RotateAround", "LookAt" };
        private static readonly HashSet<string> TransformGet = new HashSet<string> { "TransformPoint", "TransformDirection", "TransformVector", "InverseTransformPoint", "InverseTransformDirection", "InverseTransformVector", "GetChild", "Find", "IsChildOf", "GetSiblingIndex" };

        // externs of these do not move anything
        private static bool Still(string m) => m != "UnityEngineRigidbody" && (Quiet.Contains(m) || m.StartsWith("UnityEngineParticleSystem", StringComparison.Ordinal) || m.StartsWith("UnityEngineAudio", StringComparison.Ordinal) || m == "UnityEngineRenderSettings" || m == "VRCSDKBaseVRCShader" || m == "VRCSDKBaseVRCGraphics" || m == "UnityEngineTime" || m.StartsWith("VRCSDK3Data", StringComparison.Ordinal) || m.StartsWith("UnityEngineUI", StringComparison.Ordinal) || m == "UnityEngineCanvasGroup" || m.StartsWith("UnityEngineTexture", StringComparison.Ordinal) || m == "UnityEngineRenderTexture" || m == "UnityEngineObject" || Structs.Contains(m) || m == "VRCUdonCommonInterfacesIUdonEventReceiver");

        private Fx Classify(out bool foldable, out bool mutates, out bool known, out string elements)
        {
            foldable = false; mutates = false; known = true; elements = null;
            bool op = Name.StartsWith("op_", StringComparison.Ordinal), get = Name.StartsWith("get_", StringComparison.Ordinal), set = Name.StartsWith("set_", StringComparison.Ordinal);

            if (Name.StartsWith("GetComponent", StringComparison.Ordinal)) { known = Module != "UnityEngineRaycastHit"; return Fx.ReadVolatile; }

            if (Module == "SystemSingle" || Module == "SystemDouble")
            {
                if (op) { foldable = true; return Fx.Pure; }
                return Fx.ReadVolatile;
            }
            if (Numbers.Contains(Module))
            {
                if (op && Name != "op_Division" && Name != "op_Remainder") { foldable = true; return Fx.Pure; }
                if (op) return Fx.PureThrows;
                return Fx.ReadVolatile;
            }
            if (Module == "SystemBoolean")
            {
                if (op) { foldable = true; return Fx.Pure; }
                return Fx.ReadVolatile;
            }
            if (Module == "SystemConvert" && Params.Length == 1)
            {
                string from = Params[0], to = Ret;
                if (!Name.StartsWith("To", StringComparison.Ordinal) || Name == "ToString" || from == "SystemString" || from == "SystemDateTime" || from == "SystemDecimal" || to == "SystemDecimal") return Fx.ReadVolatile;
                if (from == "SystemObject") return Fx.PureThrows;
                if (from == "SystemChar" && (to == "SystemSingle" || to == "SystemDouble" || to == "SystemBoolean")) return Fx.PureThrows;
                bool wide = to == "SystemSingle" || to == "SystemDouble" || to == from || to == "SystemBoolean"
                    || to == "SystemInt32" && (from == "SystemByte" || from == "SystemSByte" || from == "SystemInt16" || from == "SystemUInt16" || from == "SystemBoolean" || from == "SystemChar")
                    || to == "SystemInt64" && (from == "SystemByte" || from == "SystemSByte" || from == "SystemInt16" || from == "SystemUInt16" || from == "SystemInt32" || from == "SystemUInt32" || from == "SystemChar")
                    || to == "SystemUInt32" && (from == "SystemByte" || from == "SystemUInt16" || from == "SystemChar");
                if (!wide) return Fx.PureThrows;
                foldable = true;
                return Fx.Pure;
            }
            if (Module == "SystemMath")
            {
                bool d = Params.Length > 0 && Params[0] == "SystemDouble" || Params.Length > 0 && Params[0] == "SystemSingle";
                foldable = d && (Name == "Truncate" || Name == "Floor" || Name == "Ceiling" || Name == "Min" || Name == "Max" || Name == "Abs") && Params[0] == "SystemDouble";
                if (Array.IndexOf(Params, "SystemDecimal") >= 0 || Name == "Sign") return Fx.PureThrows;
                if (d && Params.Length <= 2 && Array.IndexOf(Params, "SystemInt32") < 0 && Array.IndexOf(Params, "SystemMidpointRounding") < 0) return Fx.Pure;
                if ((Name == "Min" || Name == "Max") && Params.Length == 2) return Fx.Pure;
                return Fx.PureThrows;
            }
            if (Module == "UnityEngineMathf")
            {
                if (Name.StartsWith("SmoothDamp", StringComparison.Ordinal)) return Fx.ReadVolatile;
                if (Params.Length == 1 && Params[0].EndsWith("Array", StringComparison.Ordinal)) return Fx.ReadArray;
                if (Name == "Equals" || Name == "GetHashCode" || Name == "GetType" || Name == "ToString") return Fx.ReadVolatile;
                if (Name == "Abs" && Params[0] == "SystemInt32") return Fx.PureThrows;
                foldable = Name == "Abs" || Name == "Min" || Name == "Max" || Name == "Clamp" || Name == "Clamp01" || Name == "Floor" || Name == "Ceil" || Name == "FloorToInt" || Name == "CeilToInt" || Name == "get_PI" || Name == "get_Deg2Rad" || Name == "get_Rad2Deg" || Name == "get_Infinity" || Name == "get_NegativeInfinity";
                return Fx.Pure;
            }
            if (Structs.Contains(Module))
            {
                if (op || Name == "ctor") { foldable = Module == "UnityEngineVector3" || Module == "UnityEngineVector2" || Module == "UnityEngineVector4" || Module == "UnityEngineColor" || Name == "ctor" && Module == "UnityEngineQuaternion"; if (Name == "op_Equality" || Name == "op_Inequality" || Name == "op_Multiply" && Module == "UnityEngineColor") foldable = false; return Fx.Pure; }
                bool matrix = Module == "UnityEngineMatrix4x4";
                if (get)
                {
                    if (Name == "get_Item" || matrix && Params.Length > 0) return Fx.PureThrows;
                    if (matrix && (Name == "get_rotation" || Name == "get_lossyScale" || Name == "get_decomposeProjection" || Name == "get_inverse")) return Fx.ReadVolatile;
                    foldable = !Instance;
                    return Fx.Pure;
                }
                if (set || Ret == "SystemVoid" && Instance)
                {
                    mutates = true;
                    if (Name == "set_Item" || matrix && (Name == "SetRow" || Name == "SetColumn")) return Fx.PureThrows;
                    if (Name == "set_x" || Name == "set_y" || Name == "set_z" || Name == "set_w" || Name == "set_r" || Name == "set_g" || Name == "set_b" || Name == "set_a" || Name == "Normalize" || Name == "Set" || Name == "Scale") return Fx.Pure;
                    return Fx.WriteWorld; // not looked at: kept where it is
                }
                if (Name == "SmoothDamp" || Name.StartsWith("LookRotation", StringComparison.Ordinal) || Name == "ToString" || Name == "GetHashCode" || Name == "GetType" || Name == "Equals" || Name == "IntersectRay" || Name == "Raycast") { return Fx.ReadVolatile; }
                if (matrix) return Name == "MultiplyPoint3x4" || Name == "MultiplyVector" || Name == "MultiplyPoint" || Name == "TRS" || Name == "Scale" || Name == "Translate" || Name == "Rotate" ? Fx.Pure : Fx.ReadVolatile;
                if (Module == "UnityEngineVector2" || Module == "UnityEngineVector3" || Module == "UnityEngineVector4" || Module == "UnityEngineQuaternion" || Module == "UnityEngineColor") return Name == "HSVToRGB" || Name == "RGBToHSV" ? Fx.ReadVolatile : Fx.Pure;
                return Fx.ReadVolatile;
            }
            if (Module == "UnityEngineRaycastHit") return get && (Name == "get_point" || Name == "get_normal" || Name == "get_distance" || Name == "get_triangleIndex") ? Fx.Pure : Unknown(out known, get ? Fx.ReadVolatile : Fx.Barrier);
            if (Module == "SystemArray")
            {
                if (Name == "get_Length") return Fx.PureThrows;
                if (Name == "IndexOf" || Name == "LastIndexOf") return Fx.ReadArray;
                if (Name == "Copy" || Name == "Clear" || Name == "Reverse" || Name == "Sort" || Name == "CopyTo") return Fx.WriteArray;
                return Unknown(out known, Fx.Barrier);
            }
            if (Module == "SystemBuffer") return Name == "BlockCopy" || Name == "SetByte" ? Fx.WriteArray : Fx.ReadArray;
            if (Module.EndsWith("Array", StringComparison.Ordinal))
            {
                if (Name == "Get" && Params.Length == 1) { elements = Module; return Fx.ReadArray; }
                if (Name == "Set" && Params.Length == 2) { elements = Module; return Fx.WriteArray; }
                if (Name == "get_Length") return Fx.PureThrows;
                if (Name == "ctor") return Fx.ReadVolatile;
                if (Name == "Clone") return Fx.ReadVolatile;
                if (Name == "CopyTo") return Fx.WriteArray;
                return Unknown(out known, Fx.Barrier);
            }
            if (Module == "SystemString")
            {
                if (op) { foldable = true; return Fx.Pure; }
                if (Name == "Concat") { foldable = Params.Length > 0 && Array.TrueForAll(Params, p => p == "SystemString"); return foldable ? Fx.Pure : Fx.ReadVolatile; }
                if (Name == "IsNullOrEmpty" || Name == "Equals" && Params.Length == 2 && Params[1] == "SystemString") return Fx.Pure;
                if (Name == "Substring" || Name == "Contains" && Params.Length == 1 || Name == "ToUpperInvariant" || Name == "ToLowerInvariant" || Name == "ToUpper" && Params.Length == 0 || Name == "ToLower" && Params.Length == 0 || Name == "Trim" && Params.Length == 0 || Name == "IndexOf" && Params.Length == 1 || Name == "StartsWith" && Params.Length == 1 || Name == "EndsWith" && Params.Length == 1 || Name == "Replace" && Params.Length == 2 || Name == "PadLeft" || Name == "PadRight" || Name == "Equals" && Params.Length == 1 && Params[0] == "SystemString") return Fx.PureThrows;
                if (Name == "get_Length" || Name == "get_Chars") return Fx.PureThrows;
                if (Name == "CopyTo") return Fx.WriteArray;
                return Fx.ReadVolatile;
            }
            if (Module == "SystemObject")
            {
                if (op || Name == "ReferenceEquals") return Fx.Pure;
                return Fx.ReadVolatile;
            }
            if (op && (Module == "UnityEngineObject")) return Fx.ReadWorld;
            if (Module == "UnityEngineTransform")
            {
                if (TransformSet.Contains(Name)) return Fx.WriteWorld;
                if (get && Name != "get_hasChanged" || TransformGet.Contains(Name)) return Fx.ReadWorld;
                return Unknown(out known, Fx.Barrier);
            }
            if ((Module == "UnityEngineComponent" || Module == "UnityEngineGameObject" || Module.StartsWith("UnityEngine", StringComparison.Ordinal) && !Module.StartsWith("UnityEngineUI", StringComparison.Ordinal)) && (Name == "get_transform" || Name == "get_gameObject")) return Fx.ReadFrame; // never another one
            if ((Module == "UnityEngineComponent" || Module == "UnityEngineGameObject") && (Name == "get_activeSelf" || Name == "get_activeInHierarchy" || Name == "get_layer")) return Fx.ReadWorld;
            if (Module == "UnityEngineTime")
            {
                if (Name == "get_time" || Name == "get_deltaTime" || Name == "get_frameCount" || Name == "get_unscaledTime" || Name == "get_unscaledDeltaTime" || Name == "get_timeSinceLevelLoad" || Name == "get_fixedTime") return Fx.ReadFrame;
                return get ? Fx.ReadVolatile : Fx.WriteWorld;
            }
            if (Module == "VRCSDKBaseUtilities" && Name == "IsValid") return Fx.ReadWorld;
            if (Module == "VRCUdonCommonInterfacesIUdonEventReceiver")
            {
                if (Name == "GetProgramVariable" && Params.Length == 1) return Fx.ReadProgram;
                if (get && HasOut && Params.Length == 0) return Fx.ReadVolatile;
                if (Name.StartsWith("SendCustomEventDelayed", StringComparison.Ordinal)) return Fx.WriteWorld;
                return Unknown(out known, Fx.Barrier);
            }
            if (Module == "UnityEngineInput" || Module == "UnityEnginePhysics" && !set && Name != "Simulate" && Name != "SyncTransforms" && !Name.StartsWith("Ignore", StringComparison.Ordinal)) return HasOut ? Fx.ReadVolatile : Unknown(out known, Fx.Barrier);
            if (Module == "VRCSDKBaseVRCPlayerApi" && HasOut && (get || Name == "GetPosition" || Name == "GetRotation" || Name == "GetVelocity" || Name == "GetBonePosition" || Name == "GetBoneRotation" || Name == "GetTrackingData" || Name == "IsUserInVR" || Name == "IsPlayerGrounded" || Name == "IsOwner" || Name == "GetPlayerId" || Name == "GetAvatarEyeHeightAsMeters")) return Fx.ReadVolatile;
            if (Module == "VRCSDKBaseNetworking" && HasOut && (get || Name == "IsOwner" || Name == "GetOwner" || Name == "GetServerTimeInMilliseconds" || Name == "GetServerTimeInSeconds" || Name == "CalculateServerDeltaTime" || Name == "IsObjectReady")) return Fx.ReadVolatile;
            // whatever is not drawn any more hears of it at once: OnBecameInvisible runs inside "renderer.enabled = false"
            if (Module == "UnityEngineRigidbody" && (Name == "set_isKinematic" || Name == "set_detectCollisions")) return Fx.Barrier; // may end contacts
            if (Quiet.Contains(Module) && (Name == "set_enabled" || Name == "set_forceRenderingOff") && Module != "UnityEngineLight" && Module != "UnityEngineAudioSource") return Fx.Barrier;
            if (Quiet.Contains(Module)) return get ? Fx.ReadVolatile : Fx.WriteWorld;
            if (Module == "UnityEngineAnimator" && (get || Name.StartsWith("Set", StringComparison.Ordinal) || Name.StartsWith("Get", StringComparison.Ordinal))) return Name.StartsWith("Set", StringComparison.Ordinal) ? Fx.WriteWorld : Fx.ReadVolatile;
            if (Module == "UnityEngineParticleSystem" && get) return Fx.ReadVolatile;
            if (Module == "UnityEngineAnimationCurve" && Name == "Evaluate" || Module == "UnityEngineGradient" && Name == "Evaluate") return Fx.ReadVolatile;
            if (Module == "VRCSDKBaseVRCPlayerApiTrackingData" && get) return Fx.Pure;
            if (Module == "UnityEngineLayerMask" && op) return Fx.Pure;
            if (Module == "UnityEngineRenderSettings" || Module.StartsWith("UnityEngineAudio", StringComparison.Ordinal) && (get || set)) return get ? Fx.ReadVolatile : Fx.WriteWorld;
            if (Module == "VRCSDKBaseVRCShader") return Name.StartsWith("SetGlobal", StringComparison.Ordinal) ? Fx.WriteWorld : Name == "PropertyToID" ? Fx.ReadVolatile : Unknown(out known, Fx.Barrier);
            if (Module == "VRCSDKBaseVRCGraphics" && Name == "Blit") return Fx.WriteWorld;
            if (Module == "UnityEngineParticleSystem" && Name == "Emit" && Params.Length == 1) return Fx.WriteWorld;
            if (Module.StartsWith("UnityEngineParticleSystem", StringComparison.Ordinal) && Module.EndsWith("Module", StringComparison.Ordinal) && (get || set)) return get ? Fx.ReadVolatile : Fx.WriteWorld; // they stand for the system itself: nothing to write back
            if (Module == "UnityEngineParticleSystemMinMaxCurve" && Name == "ctor") return Fx.ReadVolatile;
            // lists, dictionaries and tokens: they call nobody. What a container holds changes only by the externs that write to one
            if (Module == "VRCSDK3DataDataToken")
            {
                if (op) return Name == "op_Implicit" || Name == "op_Equality" || Name == "op_Inequality" ? Fx.Pure : Fx.ReadVolatile;
                if (Name == "get_TokenType" || Name == "get_IsNull" || Name == "get_IsNumber") return Fx.Pure;
                return get && Params.Length == 0 ? Fx.PureThrows : Fx.ReadVolatile;
            }
            if (Module == "VRCSDK3DataDataList" || Module == "VRCSDK3DataDataDictionary")
            {
                if (get || Name == "ContainsKey" || Name == "ContainsValue" || Name == "Contains" || Name == "IndexOf" || Name == "LastIndexOf") { elements = "VRCSDK3Data"; return Name == "get_Capacity" ? Fx.ReadVolatile : Fx.ReadArray; }
                if (set || Name == "Add" || Name == "AddRange" || Name == "Clear" || Name == "Insert" || Name == "InsertRange" || Name == "Remove" || Name == "RemoveAt" || Name == "RemoveRange" || Name == "RemoveAll" || Name == "Reverse" || Name == "Sort" || Name == "SetValue") { elements = "VRCSDK3Data"; return Fx.WriteArray; }
                if (Name == "ctor" || Name == "TryGetValue" || Name == "GetKeys" || Name == "GetValues" || Name == "GetRange" || Name == "ShallowClone" || Name == "DeepClone" || Name == "ToArray") return Fx.ReadVolatile;
                return Unknown(out known, Fx.Barrier);
            }
            if (Module == "VRCSDK3DataVRCJson") return Fx.ReadVolatile;
            // dates and spans of time
            if (Module == "SystemDateTime" || Module == "SystemTimeSpan" || Module == "SystemDateTimeOffset") return get && Instance ? Fx.PureThrows : Fx.ReadVolatile;
            if (Module == "SystemBitConverter") return Name == "SingleToInt32Bits" || Name == "Int32BitsToSingle" || Name == "DoubleToInt64Bits" || Name == "Int64BitsToDouble" ? Fx.Pure : Name == "GetBytes" ? Fx.ReadVolatile : Params.Length > 0 && Params[0] == "SystemByteArray" ? Fx.ReadArray : Unknown(out known, Fx.Barrier);
            if (Module == "SystemType" && op) return Fx.Pure;
            // user interface: what tells its listeners about a new value (value, isOn, text of an input field, enabled) may run a program
            if (Module.StartsWith("UnityEngineUI", StringComparison.Ordinal) || Module == "UnityEngineCanvasGroup" || Module == "UnityEngineRectTransform" || Module.StartsWith("TMPro", StringComparison.Ordinal))
            {
                if (get && HasOut && Params.Length == 0) return Name == "get_transform" || Name == "get_gameObject" ? Fx.ReadFrame : Unknown(out known, Fx.ReadVolatile);
                if (Name == "SetValueWithoutNotify" || Name == "SetIsOnWithoutNotify" || Name == "SetTextWithoutNotify") return Fx.WriteWorld;
                if (set && (Module == "UnityEngineUIText" && Name != "set_enabled" || (Module == "UnityEngineUIGraphic" || Module == "UnityEngineUIImage" || Module == "UnityEngineUIRawImage") && Name != "set_enabled" || Module == "UnityEngineCanvasGroup" && (Name == "set_alpha" || Name == "set_name"))) return Fx.WriteWorld; // the others may take the focus from an input field, which then tells its listeners
                if (Module == "UnityEngineRectTransform" && (set && Name != "set_parent" || Name == "SetSizeWithCurrentAnchors" || Name == "SetInsetAndSizeFromParentEdge" || TransformSet.Contains(Name))) return Fx.WriteWorld;
            }
            if (Module.StartsWith("UnityEngineTexture", StringComparison.Ordinal) && (set || Name == "SetPixel" || Name == "SetPixels" || Name == "SetPixels32" || Name == "Apply")) return Fx.WriteWorld;
            if (Module == "UnityEngineRenderTexture" && (Name == "Create" || Name == "Release" || set)) return Fx.WriteWorld;
            if (Module == "UnityEngineCamera" && set && Name != "set_enabled" && Name != "set_targetTexture") return Fx.WriteWorld;
            if ((Module == "UnityEngineBoxCollider" || Module == "UnityEngineSphereCollider" || Module == "UnityEngineCapsuleCollider") && (Name == "set_center" || Name == "set_size" || Name == "set_radius" || Name == "set_height")) return Fx.WriteWorld;
            if (Module == "UnityEngineAnimator" && (Name == "Play" || Name == "PlayInFixedTime" || Name == "CrossFade" || Name == "CrossFadeInFixedTime" || Name == "ResetTrigger" || Name == "StringToHash")) return HasOut ? Fx.Pure : Fx.WriteWorld; // the clips' events come with the next evaluation
            if (Module == "UnityEngineObject" && (Name == "set_name" || Name == "Destroy")) return Fx.WriteWorld; // it is gone at the end of the frame, not before
            if (Module == "VRCSDK3PersistencePlayerData" && (Name.StartsWith("Get", StringComparison.Ordinal) || Name.StartsWith("TryGet", StringComparison.Ordinal) || Name == "HasKey" || Name == "IsType")) return Fx.ReadVolatile;
            if (get && HasOut && Params.Length == 0 && (Module.StartsWith("VRCSDK3Rendering", StringComparison.Ordinal) || Module.StartsWith("VRCSDK3VideoComponents", StringComparison.Ordinal) || Module.StartsWith("VRCSDK3UdonNetworkCalling", StringComparison.Ordinal) || Module.StartsWith("VRCSDK3Components", StringComparison.Ordinal))) return Unknown(out known, Fx.ReadVolatile);
            if (Module.StartsWith("VRCSDK3VideoComponents", StringComparison.Ordinal) && (Name == "GetTime" || Name == "GetDuration")) return Fx.ReadVolatile;
            // reading a property runs no program (one that is written may)
            if (get && Params.Length == 0 && HasOut && (Module.StartsWith("UnityEngine", StringComparison.Ordinal) && !Module.StartsWith("UnityEngineUI", StringComparison.Ordinal) || Module.StartsWith("TMPro", StringComparison.Ordinal) || Module == "VRCSDK3ComponentsVRCPickup" || Module == "VRCUdonCommonInterfacesIUdonEventReceiver")) return Unknown(out known, Fx.ReadVolatile);
            if (Module == "VRCSDKBaseVRCPlayerApi" && (Name == "GetPlayerCount" || Name == "GetPlayers")) return Fx.ReadVolatile;
            return Unknown(out known, Fx.Barrier);
        }

        private static Fx Unknown(out bool known, Fx fx) { known = false; return fx; }

        /// <summary>A comparison with the opposite outcome for every input, NaN included; null if there is none.</summary>
        internal ExternInfo Opposite()
        {
            if (!HasOut || Ret != "SystemBoolean" || N != 3) return null;
            string to;
            bool whole = Module == "SystemInt32" || Module == "SystemUInt32" || Module == "SystemInt64" || Module == "SystemUInt64" || Module == "SystemInt16" || Module == "SystemUInt16" || Module == "SystemByte" || Module == "SystemSByte" || Module == "SystemChar";
            switch (Name)
            {
                case "op_Equality": to = "op_Inequality"; break;
                case "op_Inequality": to = "op_Equality"; break;
                case "op_LessThan": to = whole ? "op_GreaterThanOrEqual" : null; break;
                case "op_GreaterThan": to = whole ? "op_LessThanOrEqual" : null; break;
                case "op_LessThanOrEqual": to = whole ? "op_GreaterThan" : null; break;
                case "op_GreaterThanOrEqual": to = whole ? "op_LessThan" : null; break;
                default: return null;
            }
            if (to == null || !(whole || Module == "SystemSingle" || Module == "SystemDouble" || Module == "SystemBoolean" || Module == "SystemString" || Module == "SystemObject" || Module == "UnityEngineObject")) return null;
            try { return Get(Module + ".__" + to + Signature.Substring(Signature.IndexOf("__", Module.Length + 3, StringComparison.Ordinal))); } catch (Exception) { return null; }
        }
    }
}
