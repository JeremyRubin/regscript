import RegScript.RV.Verifier.Indexed
import VerifierProductFactors

/-! Bind all four numeric conversions in rs_packed_product. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem product_add1_number : ProductOp.NumberCode code 4973 .add1 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

private theorem product_add2_number : ProductOp.NumberCode code 4973 .add2 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

theorem product_number_code (arg : ProductOp.Operand) : ProductOp.NumberCode code 4973 arg := by
  cases arg
  · exact product_left_number
  · exact product_right_number
  · exact product_add1_number
  exact product_add2_number

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
