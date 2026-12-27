import ExecBankEditReadCode
import VerifierLeaf

/-! Bind the row checks and the call to read_cell. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem cellCall : Replay.callTarget code (2437+46) = some (address 3100) := by
  decide +kernel

theorem bank_edit_read : BankOp.EditReadCode code 2437 3100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, cellCall, by decide, ?_, ?_⟩
  · intro front; cases front <;> as_aux_lemma => exact fun _ _ => rfl
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
