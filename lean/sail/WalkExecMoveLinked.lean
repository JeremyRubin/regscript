import WalkExecMoveRead
import VerifierPackedPolicy

/-! Check the shared policy call and its setup. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_move : MoveCode text walkStart 2548 5693 := by
  refine ⟨byte_leaf, walk_scan_exit, walk_policy.read, walk_policy.switch, walk_policy.mode,
    ?_, ?_, ?_⟩
  · constructor
    all_goals rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
