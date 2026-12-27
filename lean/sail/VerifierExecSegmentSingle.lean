import VerifierExecSegmentEntry
import ExecSegmentSingleCode

/-! The non-plural arm calls the verified source reader after checking
  that the descriptor table still has room for another entry. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem segment_single : SegmentOp.SingleCode code 3474 3281 := by
  exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
