import RegScript.RV.Verifier.Indexed
import ExecBankAgeCode
import VerifierExecBankDispatch

/-! Bind the bank age tag decoder and the shared register result. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_age_store : BankOp.Age.StoreCode code 2751 := by
  constructor <;> intro
  all_goals intros; rw [Indexed.replay_eq]; rfl

theorem bank_age_decode : BankOp.Age.Code code 2751 := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
