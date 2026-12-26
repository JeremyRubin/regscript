import ExecBankAgeWordCode
import VerifierExecBankAge

/-! Bind the variable-width literal arm. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_age_word : BankOp.Age.WordCode code 2437 2246 := by
  refine ⟨?_, rfl, fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
