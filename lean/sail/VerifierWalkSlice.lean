import VerifierWalkBase
import WalkOperands

/-! Instantiate the packed short SLICE helper on the release link. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_slice : WalkBatch.Slice.Reader text walkStart (walkStart+796) baseSite.take := by
  refine ⟨?_, ?_, base_scan.take, walk_scan_exit⟩
  all_goals constructor
  all_goals first
    | (intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl)
    | (intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl)
    | (rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl)

theorem walk_operands : WalkBatch.Operands text rodata dataAddress walkStart baseSite
    (walkStart+1025) (walkStart+796) :=
  ⟨walk_operand_switch, walk_shared, walk_digits, walk_join_bits, walk_hash_skip,
    walk_reduction, walk_equal, walk_slice⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
