import ExecBankAgeCode
import VerifierExecBankCursorCall

/-! Bind the bank age tag decoder and all three age stores. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_age_store : BankOp.Age.StoreCode code 3453 := by
  refine ⟨?_, fun _ => rfl, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

theorem bank_age_decode : BankOp.Age.Code code 3453 := by
  refine ⟨?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
