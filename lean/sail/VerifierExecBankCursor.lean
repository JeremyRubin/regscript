import RegScript.RV.Verifier.Indexed
import ExecBankCursorCode
import VerifierBatch

/-! The release cursor uses the same binding logic in scan and execution. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_cursor : BankOp.Cursor.Code code 2710 := by
  refine ⟨⟨_, batch_cursor⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro op w; rw [Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
