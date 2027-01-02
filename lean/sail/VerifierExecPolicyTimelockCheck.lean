import ExecPolicyTimelockCheckCode
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Bind the four timelock comparisons to the release policy image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_timelock_check : PolicyOp.Timelock.CheckCode code 5693 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
