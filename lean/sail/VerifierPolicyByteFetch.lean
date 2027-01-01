import VerifierPolicyVerify
import ExecPolicyByteFetchCode
import RegScript.RV.Verifier.Indexed

/-! Check all five jump table entries and the linked operand calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem policy_byte_fetch : PolicyOp.ByteOp.FetchCode code 5342 3561 := by
  constructor
  · intros; simp only [Indexed.replay_eq] <;> rfl
  · constructor <;> intros <;>
      first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel
  · intros; simp only [Indexed.replay_eq] <;> rfl
  · constructor <;> intros <;>
      first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel
  · intros; simp only [Indexed.replay_eq] <;> rfl
  · intros; simp only [Indexed.replay_eq] <;> rfl

theorem policy_byte_linked :
    PolicyOp.ByteOp.Linked text rodata dataAddress 5342 3561 3392 := by
  refine ⟨policy_byte_fetch, operand_code, ?_⟩
  intro domain m rom kind
  cases kind <;>
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
