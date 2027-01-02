import ExecPolicyCurveReadCode
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Check the LOADCURVE jump-table entry and common width dispatch. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_curve_read : PolicyOp.Curve.ReadCode text rodata dataAddress 5693 2548 := by
  constructor
  · intro domain m rom
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  all_goals intros; rw [← show code = loadLinked text 0 from rfl]
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
