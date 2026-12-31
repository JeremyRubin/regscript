import RegScript.RV.Verifier.Indexed
import ExecBankCursorCallCode
import VerifierExecBankCursor

/-! Resolve both word reads, inlined cursor and age dispatch in rs_deque_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_cursor_call : BankOp.Cursor.CallCode code 2539 2348 := by
  constructor
  case branch => intro w; rw [Indexed.replay_eq]; rfl
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
