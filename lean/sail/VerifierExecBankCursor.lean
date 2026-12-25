import ExecBankCursorCode
import VerifierBatch

/-! The release cursor uses the same binding logic in scan and execution. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_cursor_layout : BankOp.Cursor.Layout code 3378 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem bank_cursor : BankOp.Cursor.Code code 3378 := by
  refine ⟨⟨_, batch_cursor⟩, bank_cursor_layout, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
