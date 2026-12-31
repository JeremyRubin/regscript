import ExecPolicySchnorrClaimCode
import RegScript.RV.Verifier.Schnorr
import RegScript.RV.Verifier.Indexed

/-! Bind the register verdict lookup and eight-byte comparison. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_claim : PolicyOp.Schnorr.ClaimCode code 5333 3383 := by
  refine ⟨?_, ?_, by decide, ?_, Schnorr.register_width, ?_, Schnorr.register_compare⟩ <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
