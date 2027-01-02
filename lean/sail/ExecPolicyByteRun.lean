import ExecPolicyByteBinary
import ExecPolicyByteUnary
import ExecPolicyByteDispatch
import ExecPolicyByteFetch

/-! Resolve the funded byte operation after reading its operands.
  A unary operation has an initialized empty second span. Both
  paths leave the complete output at the shared writer entry. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

structure RunCode (code : List Insn) (policy : Nat) : Prop where
  dispatch : DispatchCode code policy
  binary : BinaryCode code policy
  unary : UnaryCode code policy

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel i j : Nat} {xs ys : Bytes} {kind : Kind}

theorem RunCode.run (code : RunCode (loadLinked text 0) policy)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+259) w m)
    (active : Active domain v w pc m)
    (first : Pair.Span domain v m 576 i xs) (second : Pair.Span domain v m 560 j ys)
    (leftSafe : Safe v i xs) (rightSafe : Safe v j ys)
    (right : w 10 = ys.length) (limit : max xs.length ys.length ≤ 520)
    (op : v 12 = kind.code.toNat) (unary : kind.binary = false → ys = []) :
    Link.ThroughMemory text domain
      (fun back => Done text domain back v pc policy m (kind.output xs ys)) s := by
  obtain ⟨_, _, ready, branch⟩ := code.dispatch.run image hit active first second
    leftSafe rightSafe right limit
  rw [op] at branch
  cases kind with
  | xor | and | or => exact code.binary.run image branch ready op rfl
  | invert | reverse =>
    have empty := unary rfl
    subst ys
    apply Link.ThroughMemory.done
    exact code.unary.run image (by rw [op]; exact branch) ready op rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
