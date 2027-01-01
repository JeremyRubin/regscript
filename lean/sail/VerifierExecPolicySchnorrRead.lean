import ExecPolicySchnorrReadCode
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Bind kind 36 and its three operand calls to the linked image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_read : PolicyOp.Schnorr.ReadCode text rodata dataAddress 5342 3561 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro domain m rom
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  all_goals constructor <;> intros <;>
      first | (rw [← show code = loadLinked text 0 from rfl, Indexed.replay_eq] <;> rfl)
            | (rw [← show code = loadLinked text 0 from rfl, Indexed.direct_eq] <;> rfl)
            | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
