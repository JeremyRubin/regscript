import WalkExecMoveLinked
import WalkExecPackedCall

/-! Check rs_policy_op, rs_packed_slice, rs_packed_product and
  rs_deque_op at their actual call sites in the linked rs_walk_step. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_packed : PackedCode text walkStart 2323 4960 3712 4664 2526 := by
  refine ⟨exec_move, ⟨walk_policy.slice.entry.mode, ?_, by decide +kernel⟩,
    ⟨walk_policy.product.scan, ?_, by decide +kernel⟩, ⟨_, bank_entry⟩,
    ?_, by decide +kernel, ?_⟩
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  intro route op w
  unfold packedResume
  repeat' first | split | rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
