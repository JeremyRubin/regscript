import VerifierWalkPolicy
import WalkPolicySwitch

/-! Check the packed POLICY dispatcher and its selected readers. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_policy_switch : WalkBatch.PackedPolicy.Switch code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  all_goals intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
