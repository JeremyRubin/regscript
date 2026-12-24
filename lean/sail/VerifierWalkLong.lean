import VerifierWalkSlice
import WalkLongScan

/-! Link the three long forms of the slice reader. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_long : WalkBatch.LongSlice.Long text walkStart (walkStart+866) baseSite.take := by
  refine ⟨walk_slice, ⟨?_, ?_, by decide +kernel, ?_⟩, ?_, ?_⟩
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl
  · constructor
    all_goals first | (intro op w; rfl) | (intro w; rfl)
  refine ⟨?_, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
  · intro op w; rfl
  · intro w; rfl
  all_goals intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
