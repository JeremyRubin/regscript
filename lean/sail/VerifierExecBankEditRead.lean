import RegScript.RV.Verifier.Indexed
import ExecBankEditReadCode
import VerifierLeaf

/-! Bind the row checks and the call to read_cell. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem cellCall : Replay.callTarget code (2539+46) = some (address 3202) := by
  rw [Indexed.direct_eq]; rfl

theorem bank_edit_read : BankOp.EditReadCode code 2539 3202 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, cellCall, by decide, ?_, ?_⟩
  · intro front; cases front <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
