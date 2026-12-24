/*
 * Unofficial UdonSharp Optimizer
 * Written by BlueAmulet
 */

using System.Collections.Generic;
using UdonSharp.Compiler.Assembly;
using UdonSharp.Compiler.Assembly.Instructions;
using UdonSharp.Compiler.Emit;

namespace UdonSharpOptimizer.Optimizations
{
    internal sealed class OPTCopyLoad : BaseOptimization
    {
        protected override string GUILabel => "Copy Load";

        public override bool Enabled => OptimizerSettings.Instance.CopyAndLoad;

        // "Vector3 b = a; b.Normalize();" with b never read again: pushing a instead of its copy would change a.
        // A struct's own method without a result (setters are such) writes to the struct it is called on; ref and out write to theirs.
        private static bool WritesThrough(IList<AssemblyInstruction> instrs, int push, Value copy)
        {
            if (!copy.UdonType.SystemType.IsValueType)
            {
                return false;
            }
            for (int k = push + 1; k < instrs.Count; k++)
            {
                if (instrs[k] is PushInstruction || instrs[k] is Comment)
                {
                    continue;
                }
                if (!(instrs[k] is ExternInstruction extInst))
                {
                    // an extern found at run time, a jump: not known
                    return true;
                }
                string signature = extInst.Extern.ExternSignature;
                if (signature.Contains("Ref_") || signature.Contains("Ref__"))
                {
                    return true;
                }
                return signature.EndsWith("__SystemVoid", System.StringComparison.Ordinal) && signature.StartsWith(copy.UdonType.ExternSignature + ".", System.StringComparison.Ordinal);
            }
            return true;
        }

        public override void ProcessInstruction(OptimizerContext context, IList<AssemblyInstruction> instrs, int i)
        {
            // Remove Copy: Copy + Push
            if (instrs[i] is CopyInstruction cInst
                && i < instrs.Count - 1
                && instrs[i + 1] is PushInstruction pInst
                && Optimizer.IsPrivate(cInst.TargetValue)
                && cInst.TargetValue.UniqueID == pInst.PushValue.UniqueID
                && !context.HasJump(pInst)
                && !WritesThrough(instrs, i + 1, cInst.TargetValue)
                && !context.ReadScan(n => n == i + 1, cInst.TargetValue))
            {
                instrs[i] = context.TransferInstr(CopyComment("OPTCopyLoad", cInst), cInst);
                instrs[i + 1] = context.TransferInstr(new PushInstruction(cInst.SourceValue), pInst);
                CountRemoved(context, 3); // PUSH, PUSH, COPY
            }
        }
    }
}
