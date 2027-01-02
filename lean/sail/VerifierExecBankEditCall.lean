import RegScript.RV.Verifier.Indexed
import ExecBankEditReturn
import ExecBankEditFee
import VerifierLeaf

/-! Bind both debits, the descriptor updates and the two deque_store calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_replace_fee : BankOp.EditFeeCode code 2751 (2751+50) 19 14 := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

theorem bank_front_fee : BankOp.EditFeeCode code 2751 (2751+373) 10 12 := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

private theorem replaceCall : Replay.callTarget code (2751+65) = some (address 3455) := by
  rw [Indexed.direct_eq]; rfl

private theorem frontCall : Replay.callTarget code (2751+392) = some (address 3455) := by
  rw [Indexed.direct_eq]; rfl

theorem bank_replace : BankOp.ReplaceCode code 2751 3455 := by
  refine ⟨?_, replaceCall⟩ <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

theorem bank_front : BankOp.FrontCode code 2751 3455 := by
  refine ⟨?_, ?_, ?_, ?_, frontCall⟩ <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

theorem bank_edit_return : BankOp.EditReturnCode code 2751 := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
