import ExecPolicyByteBinary
import ExecPolicyByteUnary
import ExecPolicyByteCharge
import ExecPolicyByteFetch

/-! Resolve the funded byte operation after reading its operands.
  A unary operation has an initialized empty second span. Both
  paths leave the complete output at the shared writer entry. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

open WalkBatch CSource.Charge

structure RunCode (code : List Insn) (policy : Nat) : Prop where
  charge : ChargeCode code policy
  binary : BinaryCode code policy
  unary : UnaryCode code policy

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel i j : Nat} {work : Work} {xs ys : Bytes} {kind : Kind}

theorem RunCode.run (code : RunCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+277) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (first : Pair.Span domain v m 560 i xs) (second : Pair.Span domain v m 544 j ys)
    (leftSafe : Safe v i xs) (rightSafe : Safe v j ys)
    (right : w 10 = ys.length) (limit : max xs.length ys.length ≤ 520)
    (op : v 12 = kind.code.toNat) (unary : kind.binary = false → ys = []) :
    if work.remaining.toNat < VM.units (xs.length+ys.length) then Answer text domain s v pc m false
    else Done text domain s v pc policy (receipt v m (bodyCost work (VM.units (xs.length+ys.length))))
      (kind.output xs ys) := by
  have charged := code.charge.run layout image hit active data first second leftSafe rightSafe
    right limit
  split
  · rename_i short
    rwa [if_pos short] at charged
  rename_i enough
  rw [if_neg enough] at charged
  obtain ⟨_, _, ready, branch⟩ := charged
  rw [op] at branch
  cases kind with
  | xor | and | or => exact code.binary.run image branch ready op rfl
  | invert | reverse =>
    have empty := unary rfl
    subst ys
    exact code.unary.run image (by rw [op]; exact branch) ready op rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
