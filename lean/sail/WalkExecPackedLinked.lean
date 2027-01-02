import WalkExecMoveLinked
import WalkExecPackedDispatch

/-! Check rs_policy_op, rs_packed_slice, rs_packed_product and
  rs_deque_op at their actual call sites in the linked rs_walk_step. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_packed : PackedCode text walkStart 2548 5693 4153 5333 2751 := by
  refine ⟨exec_move, ⟨walk_policy.slice.entry.mode, ?_, ?_⟩,
    ⟨walk_policy.product.scan, ?_, ?_⟩, ⟨_, bank_entry⟩, ?_, ?_⟩
  · rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]
  intro route op w
  unfold packedResume
  repeat' first | split | rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
