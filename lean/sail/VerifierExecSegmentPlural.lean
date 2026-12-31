import ExecSegmentPluralCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind the plural selector and its three length paths. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem segment_plural : PluralCode code 3705 := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
