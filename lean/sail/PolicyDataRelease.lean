import PolicyDataCode
import VerifierSourceOperand
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Match the MOVE handler and table entry to the linked verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem operandCall : Replay.callTarget code (5333+448) = some (address 3552) := by
  rw [Indexed.direct_eq] <;> rfl

private theorem writeCall : Replay.callTarget code (5333+769) = some (address 3108) := by
  rw [Indexed.direct_eq] <;> rfl

private theorem moveDebit (op : Alu) (w : Registers) :
    runSegment code op 7 (5333+456) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      let t := PolicyOp.Move.paid op w spent ptr
      .write 4 (op.plus (w 8) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        .tail (address (5333+767)) t := by simp only [Indexed.replay_eq] <;> rfl

theorem policy_move_code : PolicyOp.Move.Code code 5333 3552 3108 := by
  refine ⟨?_, operandCall, by decide, ?_, ?_, moveDebit, ?_, writeCall, ?_⟩
  all_goals intros; simp only [Indexed.replay_eq] <;> rfl

theorem policy_move_handler :
    PolicyOp.Move.Handler text rodata dataAddress 5333 3552 3383 3108 := by
  refine ⟨policy_exec_entry, policy_move_code, operand_code, ?_⟩
  intro domain m rom
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
