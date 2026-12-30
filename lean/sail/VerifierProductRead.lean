import VerifierPolicyVerify
import ExecProductReadCode

/-! Check the byte and source calls at all four packed product sites. -/
namespace RegScript.RV64.SailProof

open Verifier ProductOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem product_left : ReadCode code 4664 (4664+38) 2323 3370 := by
  constructor <;> intros <;> first | rfl | decide +kernel

private theorem product_right : ReadCode code 4664 (4664+76) 2323 3370 := by
  constructor <;> intros <;> first | rfl | decide +kernel

private theorem product_first_addend : ReadCode code 4664 (4664+136) 2323 3370 := by
  constructor <;> intros <;> first | rfl | decide +kernel

private theorem product_second_addend : ReadCode code 4664 (4664+174) 2323 3370 := by
  constructor <;> intros <;> first | rfl | decide +kernel

theorem product_read (arg : ProductOp.Operand) :
    ReadCode code 4664 (4664+arg.start) 2323 3370 := by
  cases arg
  · exact product_left
  · exact product_right
  · exact product_first_addend
  exact product_second_addend

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
