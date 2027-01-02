import RegScript.RV.Verifier.Indexed
import ExecProductNumberCode

/-! Bind the two multiplicands in rs_packed_product. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem product_left_number : ProductOp.NumberCode code 5333 .left := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

theorem product_right_number : ProductOp.NumberCode code 5333 .right := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
