import VerifierWalkSwitch
import WalkReduction
import WalkDigits
import WalkHashSkip
import WalkEqualScan

/-! Link the base operand paths of rs_walk_step to the release scanner. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_take : WalkBatch.TailTake text walkStart baseSite.take := by
  refine ⟨walk_scan_exit, base_scan.take, ?_, ?_, ?_⟩
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_join_bits : WalkBatch.JoinBits text walkStart baseSite.take :=
  ⟨walk_take, by intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_hash_skip : WalkBatch.HashSkip text walkStart baseSite := by
  refine ⟨walk_take, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  all_goals first
    | (intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl)
    | (intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl)
    | (rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_digits : WalkBatch.Digits text walkStart baseSite.byte baseSite.take := by
  refine ⟨⟨base_scan.byte, walk_scan_exit, ?_, ?_, ?_⟩, walk_take, ?_⟩
  all_goals first
    | (intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl)
    | (intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl)
    | (rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_reduction :
    WalkBatch.Reduction text walkStart baseSite.byte baseSite.take := by
  refine ⟨⟨base_scan.byte, walk_scan_exit, ?_, ?_, ?_⟩, base_scan.take,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl)
    | (intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl)
    | (rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_equal : WalkBatch.Equality.Reader text walkStart (walkStart+1025)
    baseSite.byte baseSite.take := by
  refine ⟨?_, base_scan.byte, base_scan.take, walk_scan_exit⟩
  constructor
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
