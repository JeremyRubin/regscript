import VerifierWalkRanges
import WalkLoopEnter

/-! Bind the repeat guard, debit and continuation stores at rs_walk_step. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_loop_code : WalkBatch.LoopCode code walkStart batchId.reader := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl

theorem walk_loop : WalkBatch.LoopEntry text walkStart batchId.reader :=
  ⟨byte_leaf, walk_loop_code, walk_pop⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_body_cost : WalkBatch.Fee code walkStart := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_loop_push : WalkBatch.PushLoop code walkStart := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl

theorem walk_repeat : WalkBatch.LoopStep text walkStart batchId.reader :=
  ⟨walk_loop, walk_body_cost, walk_loop_push, walk_resume⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
