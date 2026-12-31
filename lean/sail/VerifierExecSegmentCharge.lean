import ExecSegmentChargeCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Both segment loops charge once on entry and once on return. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem list_charge : ChargeCode code 3638 .list := by
  constructor
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl) | rfl

theorem counted_charge : ChargeCode code (3564+7) .counted := by
  constructor
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl) | rfl

theorem list_entry : ListCode code 3638 := by
  constructor
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl) | rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
