import ExecBankAgeOrdinalCode
import VerifierExecBankCursorCall

/-! Bind ordinal operands and the register discriminator to rs_deque_op. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_age_ordinal : BankOp.Age.OrdinalCode code 3453 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
