import ExecPolicySchnorrLengths
import RegScript.RV.Verifier.Indexed

/-! Bind the three operand length checks to the release policy. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_lengths : PolicyOp.Schnorr.LengthCode code 5693 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
