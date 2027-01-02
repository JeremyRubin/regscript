import VerifierWalkSlice
import WalkLongScan

/-! Link the three long forms of the slice reader. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_long : WalkBatch.LongSlice.Long text walkStart (walkStart+796) baseSite.take := by
  refine ⟨walk_slice, ⟨?_, ?_, by rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl, ?_⟩, ?_, ?_⟩
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · constructor
    all_goals first | (intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl) | (intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl)
  refine ⟨?_, by rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  all_goals intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
