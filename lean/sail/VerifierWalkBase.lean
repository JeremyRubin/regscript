import VerifierWalk
import WalkBaseCall

/-! Link the base operand paths of walk_step to the release scanner. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem ordinary_base_call : WalkBatch.BaseCall code (walkStart+192) baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_base_call : WalkBatch.BaseCall code (walkStart+459) baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
