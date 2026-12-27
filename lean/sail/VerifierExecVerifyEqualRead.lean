import ExecVerifyEqualReadCode
import VerifierLeaf

/-! Bind both right-operand paths of VERIFY_EQUAL to rs_base_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem equal_read_code : BaseOp.EqualRead code 3851 2234 2216 3281 := by
  constructor <;> intros <;> first | rfl | decide +kernel | constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
