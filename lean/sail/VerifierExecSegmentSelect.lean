import VerifierExecSegmentEntry
import ExecSegmentSelectCode

/-! Tie the segment selector loop and its signed branch to the image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem segment_select : SegmentOp.SelectCode code 3474 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
