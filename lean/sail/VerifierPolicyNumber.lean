import Verifier
import ExecPolicyNumberCode

/-! Both copies of the numeric conversion in the release verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_number_code (side : Bool) : PolicyOp.Number.Code code 6361 side := by
  cases side <;> constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
