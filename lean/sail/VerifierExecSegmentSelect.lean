import ExecSegmentSelectCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Check the two selector loops and their shared append call. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem counted_select : SelectCode code (3564+7) 3705 .counted := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

theorem list_select : SelectCode code 3638 3705 .list := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

theorem append_layout : AppendCode code 3705 := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
