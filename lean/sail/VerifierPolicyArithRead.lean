import VerifierPolicyVerify
import ExecPolicyArithReadCode
import RegScript.RV.Verifier.Indexed

/-! Match the two arithmetic reader sites and the jump table shared
  by the four single-result numeric operations. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem arithmetic_left :
    PolicyOp.Arith.ReadCode code 5333 (5333+67) 2336 3383 := by
  constructor <;> intros <;>
      first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

private theorem arithmetic_right :
    PolicyOp.Arith.ReadCode code 5333 (5333+596) 2336 3383 := by
  constructor <;> intros <;>
      first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

theorem policy_arith_input :
    PolicyOp.Arith.InputCode text rodata dataAddress 5333 2336 3383 := by
  refine ⟨byte_leaf, arithmetic_left, arithmetic_right, ?_⟩
  intro domain m rom i lo hi
  have select : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    have split : i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
    rcases split with h | h | h | h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    exact .inr (.inr (.inr (Fin.ext h)))
  rcases select with rfl | rfl | rfl | rfl <;>
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
