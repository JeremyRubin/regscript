import VerifierPolicyVerify
import ExecPolicyByteFetchCode

/-! Check all five jump table entries and the linked operand calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem policy_byte_fetch : PolicyOp.ByteOp.FetchCode code 5109 3688 := by
  constructor
  · intros; rfl
  · constructor <;> intros <;> first | rfl | decide +kernel
  · intros; rfl
  · constructor <;> intros <;> first | rfl | decide +kernel
  · intros; rfl
  · intros; rfl

theorem policy_byte_linked :
    PolicyOp.ByteOp.Linked text rodata dataAddress 5109 3688 3519 := by
  refine ⟨policy_byte_fetch, operand_code, ?_⟩
  intro domain m rom kind
  cases kind <;>
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
