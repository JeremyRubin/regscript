import ExecBankAgeRegisterCode
import VerifierExecBankCursorCall

/-! Resolve the register path and the eight-byte gather. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_age_register : BankOp.Age.RegisterCode code 3453 := by
  constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
