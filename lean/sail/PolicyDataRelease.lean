import PolicyDataCode
import VerifierSourceOperand
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Match the scalar JOIN copy kernel and table entry to the linked verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem operandCall : Replay.callTarget code (5693+446) = some (address 3764) := by
  rw [Indexed.direct_eq] <;> rfl

private theorem writeCall : Replay.callTarget code (5693+758) = some (address 3320) := by
  rw [Indexed.direct_eq] <;> rfl

theorem policy_move_code : PolicyOp.Move.Code code 5693 3764 3320 := by
  refine ⟨?_, operandCall, by decide, ?_, ?_, ?_, writeCall, ?_⟩
  all_goals intros; simp only [Indexed.replay_eq] <;> rfl

theorem policy_move_handler :
    PolicyOp.Move.Handler text rodata dataAddress 5693 3764 3595 3320 := by
  refine ⟨policy_exec_entry, policy_move_code, operand_code, ?_⟩
  intro domain m rom
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
