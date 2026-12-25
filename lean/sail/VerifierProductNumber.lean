import Verifier
import ExecProductNumberCode

/-! Bind all four numeric conversions in rs_packed_product. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem product_number_code (arg : ProductOp.Operand) : ProductOp.NumberCode code 6065 arg := by
  cases arg <;> constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
