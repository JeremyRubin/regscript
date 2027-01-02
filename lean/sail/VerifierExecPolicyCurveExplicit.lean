import ExecPolicyCurveExplicitCode
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Bind the explicit LOADCURVE path and its callback return. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_curve_explicit : PolicyOp.Curve.ExplicitCode code 5693 2530 := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
