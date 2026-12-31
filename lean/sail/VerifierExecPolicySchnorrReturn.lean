import ExecPolicySchnorrReturn
import RegScript.RV.Verifier.Indexed

/-! Bind the callback status branch and the literal verdict comparison
  to the release instructions. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_schnorr_return : PolicyOp.Schnorr.ReturnCode code 5333 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
