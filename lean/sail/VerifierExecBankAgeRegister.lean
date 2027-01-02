import RegScript.RV.Verifier.Indexed
import ExecBankAgeRegisterCode
import VerifierExecBankAge

/-! Resolve the register path and the eight-byte gather. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_age_register : BankOp.Age.RegisterCode code 2548 := by
  constructor
  case span => intro shadow; cases shadow <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl
  all_goals intros; rw [Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
