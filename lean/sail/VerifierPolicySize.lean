import VerifierSourceOperand
import ExecPolicySizeCode

/-! Bind both SIZE paths, including the tail jump and direct call to
  the same word writer, to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_size_code : PolicyOp.Size.Code code 4778 3450 4754 := by
  constructor <;> intros <;> first | rfl | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_size_linked :
    PolicyOp.Size.Linked text rodata dataAddress 4778 3450 3281 4754 := by
  refine ⟨policy_size_code, operand_code, ?_⟩
  intro domain m rom
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
