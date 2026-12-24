import WalkExecMoveRead
import VerifierPackedPolicy
import VerifierExecEffect

/-! Check both intervening jumps to the already verified policy call. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_move : MoveCode text walkStart 3216 6361 := by
  refine ⟨byte_leaf, walk_scan_exit, walk_policy.read, walk_policy.switch, walk_policy.mode,
    ?_, ?_, exec_effect.call⟩ <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
