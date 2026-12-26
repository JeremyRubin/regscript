import Verifier
import ExecProductNumberCode

/-! Bind the two multiplicands in rs_packed_product. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem product_left_number : ProductOp.NumberCode code 4482 .left := by
  constructor <;> intros <;> rfl

theorem product_right_number : ProductOp.NumberCode code 4482 .right := by
  constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
