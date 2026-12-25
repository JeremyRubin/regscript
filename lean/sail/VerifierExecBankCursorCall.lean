import ExecBankCursorCallCode
import VerifierExecBankCursor

/-! Resolve both word reads, cursor call and age dispatch in rs_deque_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_cursor_call : BankOp.Cursor.CallCode code 3453 3228 3378 := by
  refine ⟨?_, rfl, fun _ => rfl, ?_, rfl, fun _ => rfl,
    ?_, rfl, fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
