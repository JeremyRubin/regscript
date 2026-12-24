import PolicyDataCode
import VerifierSourceOperand
import VerifierExecPolicy

/-! Match the MOVE handler and table entry to the linked verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_move_code : PolicyOp.Move.Code code 6361 4423 4027 := by
  constructor <;> intros <;> first | rfl | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_move_handler :
    PolicyOp.Move.Handler text rodata dataAddress 6361 4423 4268 4027 := by
  refine ⟨policy_exec_entry, policy_move_code, operand_code, ?_⟩
  intro domain m rom
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
