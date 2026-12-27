import ExecPolicyCurveExplicitCode
import VerifierExecPolicy

/-! Bind the explicit LOADCURVE path and its callback return. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_curve_explicit : PolicyOp.Curve.ExplicitCode code 4778 2216 := by
  exact ⟨fun _ _ => rfl, by decide +kernel, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
