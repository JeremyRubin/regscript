import RegScript.RV.Verifier.Indexed
import ExecPolicyNumberCode

/-! Both copies of the numeric conversion in the release verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_number_code (side : Bool) : PolicyOp.Number.Code code 5333 side := by
  cases side <;> constructor <;> intros <;>
    simp only [Indexed.replay_eq, PolicyOp.Number.operand, Bool.false_eq_true, ↓reduceIte] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
