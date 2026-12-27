import ExecPolicySchnorrReadCode
import VerifierExecPolicy

/-! Bind kind 36 and its three operand calls to the linked image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_read : PolicyOp.Schnorr.ReadCode text rodata dataAddress 4778 3450 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro domain m rom
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  all_goals constructor <;> intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
