import ExecPolicyCurveReadCode
import VerifierExecPolicy

/-! Check the LOADCURVE jump-table entry and common width dispatch. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_curve_read : PolicyOp.Curve.ReadCode text rodata dataAddress 4778 2234 := by
  refine ⟨?_, fun _ _ => rfl, by decide +kernel, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  intro domain m rom
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
