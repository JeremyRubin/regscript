import RegScript.RV.Verifier.Indexed
import ExecBankAgeOrdinalCode
import VerifierExecBankAge

/-! Bind ordinal operands and the register discriminator to rs_deque_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_age_ordinal : BankOp.Age.OrdinalCode code 2751 := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
