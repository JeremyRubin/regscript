import PolicyDataCode
import VerifierSourceOperand
import VerifierExecPolicy

/-! Match the MOVE handler and table entry to the linked verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem operandCall : Replay.callTarget code (4960+444) = some (address 3539) := by
  decide +kernel

private theorem writeCall : Replay.callTarget code (4960+749) = some (address 3095) := by
  decide +kernel

private theorem moveDebit (op : Alu) (w : Registers) :
    runSegment code op 7 (4960+452) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      let t := PolicyOp.Move.paid op w spent ptr
      .write 4 (op.plus (w 8) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        .tail (address (4960+747)) t := rfl

theorem policy_move_code : PolicyOp.Move.Code code 4960 3539 3095 :=
  ⟨fun _ _ => rfl, operandCall, by decide, fun _ => rfl, fun _ _ => rfl, moveDebit,
    fun _ _ => rfl, writeCall, fun _ => rfl⟩

theorem policy_move_handler :
    PolicyOp.Move.Handler text rodata dataAddress 4960 3539 3370 3095 := by
  refine ⟨policy_exec_entry, policy_move_code, operand_code, ?_⟩
  intro domain m rom
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
