import RegScript.RV.Verifier.Indexed
import ExecHashPathLoopCode

/-! Bind sibling selection, height stores and both loop exits to rs_hash_op. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_path_loop : HashOp.PathLoopCode code 6982 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
