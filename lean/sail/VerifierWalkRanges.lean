import VerifierWalkHeaders
import WalkNative

/-! Check the continuation slots and loop revisits at rs_walk_step. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_end : WalkBatch.EndCode code walkStart := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_stack : WalkBatch.Locate code walkStart := by
  constructor
  intro op w
  rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_resume : WalkBatch.Resume code walkStart := by
  constructor
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

theorem walk_ranges : WalkBatch.Ranges text walkStart :=
  ⟨verifier_image, walk_entry, walk_end, walk_stack, walk_resume, walk_pop⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_count : WalkBatch.CountCode code walkStart := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_revisit : WalkBatch.Revisit code walkStart := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

theorem walk_continuations : WalkBatch.Continuations text walkStart :=
  ⟨walk_ranges, walk_count, walk_revisit⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
