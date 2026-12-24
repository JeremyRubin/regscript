import VerifierWalkBase
import WalkSliceCode

/-! Instantiate the packed short SLICE helper on the release link. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_slice : WalkBatch.Slice.Reader text walkStart (walkStart+866) baseSite.take := by
  refine ⟨?_, base_scan.take, walk_scan_exit⟩
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
