import ExecBankEditReturn
import ExecBankEditFee
import VerifierLeaf

/-! Bind both debits, the descriptor updates and the two deque_store calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_replace_fee : BankOp.EditFeeCode code 2437 (2437+50) 19 14 := by
  constructor <;> intro op w <;> rfl

theorem bank_front_fee : BankOp.EditFeeCode code 2437 (2437+373) 10 12 := by
  constructor <;> intro op w <;> rfl

private theorem replaceCall : Replay.callTarget code (2437+65) = some (address 3141) := by
  decide +kernel

private theorem frontCall : Replay.callTarget code (2437+392) = some (address 3141) := by
  decide +kernel

theorem bank_replace : BankOp.ReplaceCode code 2437 3141 := by
  exact ⟨fun _ _ => rfl, replaceCall⟩

theorem bank_front : BankOp.FrontCode code 2437 3141 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, frontCall⟩

theorem bank_edit_return : BankOp.EditReturnCode code 2437 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
