import ExecVerifyEqualCompareCode
import VerifierExecPolicy

/-! Check the base verifier's VERIFY_EQUAL branch and the linked memcmp target. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem verify_equal_compare : BaseOp.EqualCompare code 5192 := by
  constructor <;> intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
