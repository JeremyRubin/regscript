import VerifierLeaf
import ExecSegmentCount
import ExecSegmentFrame

/-! Bind the segment-count reader and the segment-list frame to the
  exact reader, tail jump and reload sequence in the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem segment_count : SegmentOp.CountCode code 3462 3474 := by
  constructor <;> intros <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem segment_layout : SegmentOp.Layout code 3474 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
