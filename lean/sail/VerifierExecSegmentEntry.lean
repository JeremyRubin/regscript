import VerifierLeaf
import ExecSegmentCount
import RegScript.RV.Verifier.Indexed

/-! Check both frame layouts and the count read against the release link. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem counted_enter : Push code 3573 .plain := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

theorem list_enter : Push code 3647 .plain := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

theorem counted_layout : Layout code (3573+7) .plain := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

theorem list_layout : Layout code 3647 .plain := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

theorem counted_prefix : CountCode code 3573 := by
  constructor
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
