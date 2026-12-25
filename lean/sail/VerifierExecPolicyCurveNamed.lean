import ExecPolicyCurveNamedCode
import VerifierExecPolicy

/-! Bind both named LOADCURVE selectors and their stores to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_curve_named : PolicyOp.Curve.Named.Code text 6361 3285 := by
  refine ⟨compact_leaf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
