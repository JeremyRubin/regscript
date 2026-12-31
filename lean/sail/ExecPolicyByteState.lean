import ExecPolicyPairMemory
import RegScript.CPolicyBytes

/-! The byte operations place up to 520 output bytes below both
  operand descriptors and all saved registers in the policy frame. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

def Safe (v : Registers) (p : Nat) (xs : Bytes) :=
  xs.length ≠ 0 → p+xs.length ≤ base v+16 ∨ base v+536 ≤ p

structure Ready (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (i j : Nat) (xs ys : Bytes) : Prop extends Active domain v w pc m where
  first : Pair.Span domain v m 576 i xs
  second : Pair.Span domain v m 560 j ys
  leftSafe : Safe v i xs
  rightSafe : Safe v j ys
  rightSize : w 10 = ys.length
  leftSize : w 11 = xs.length
  size : w 13 = max xs.length ys.length
  bound : max xs.length ys.length ≤ 520

/-- A suffix call may use s2 for the result length. The writer only
needs the machine and destination registers from the active frame. -/
def Done (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (out : Bytes) :=
  ∃ n t a, Frame domain v t pc a ∧ t 8 = v 10 ∧ t 9 = v 13 ∧ t 13 = out.length ∧
    SourceOp.Borrow domain a (base v+16) out ∧
    (∀ k, k < base v+16 ∨ base v+536 ≤ k → a k = m k) ∧
    Link.AtPC text domain s n (policy+766) t a

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
