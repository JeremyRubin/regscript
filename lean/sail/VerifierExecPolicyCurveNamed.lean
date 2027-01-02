import ExecPolicyCurveNamedCode
import VerifierLeaf
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Bind both named LOADCURVE selectors and their stores to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_curve_named : PolicyOp.Curve.Named.Code text 5693 2617 := by
  refine ⟨compact_leaf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros; rw [← show code = loadLinked text 0 from rfl]
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
