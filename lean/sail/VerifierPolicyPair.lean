import VerifierPolicyVerify
import ExecPolicyPairRun
import RegScript.RV.Verifier.Indexed

/-! Bind the two operand reads in EQUAL, BOOLAND and BOOLOR
  to the linked policy blocks and their shared source reader. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem policy_equal_operands :
    PolicyOp.Pair.Code code 5693 3764 (5693+353) := by
  constructor <;> constructor <;> intros <;>
      first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

private theorem policy_bool_operands :
    PolicyOp.Pair.Code code 5693 3764 (5693+110) := by
  constructor <;> constructor <;> intros <;>
      first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

theorem policy_pair_linked :
    PolicyOp.Pair.Linked text rodata dataAddress 5693 3764 3595 := by
  refine ⟨policy_equal_operands, policy_bool_operands, operand_code, ?_⟩
  intro domain m rom i selected
  rcases selected with h | h | h
  · have eq : i = ⟨2, by decide⟩ := Fin.ext h
    subst i
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  · have eq : i = ⟨8, by decide⟩ := Fin.ext h
    subst i
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  have eq : i = ⟨9, by decide⟩ := Fin.ext h
  subst i
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
