import Execution.Audit

/-! Stack bounds below the deque frame for the linked writer calls.
  Expose the sums to omega so the stack proof checks each component. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

-- JOIN_BITS reaches rs_write_value via walk_step, rs_base_op and write_uint.
scoped notation "writerDepth" => (80 + 1648 + 16 : Nat)
-- write_cell spills 64 bytes and deque_push spills 16.
scoped notation "execStackDepth" => (writerDepth + 64 : Nat)
-- verify_input also allocates the deque frame above walk_step.
scoped notation "inputStackDepth" => (22576 + execStackDepth : Nat)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
