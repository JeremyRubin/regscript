import VerifierPushSelect
import PushWidth

/-! Verify width and fixed-length tests on the linked bank writer. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem push_width : PushOp.WidthCode code 4184 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
