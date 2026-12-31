import VerifierWalkBase
import WalkOperands

/-! Instantiate the packed short SLICE helper on the release link. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_slice : WalkBatch.Slice.Reader text walkStart (walkStart+581) baseSite.take := by
  refine ⟨?_, base_scan.take, walk_scan_exit⟩
  constructor
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl

theorem walk_operands : WalkBatch.Operands text rodata dataAddress walkStart baseSite
    (walkStart+697) (walkStart+581) :=
  ⟨walk_operand_switch, walk_shared, walk_digits, walk_reduction, walk_equal, walk_slice⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
