import ExecBankAgeRegisterCode
import VerifierExecBankAge

/-! Resolve the register path and the eight-byte gather. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_age_register : BankOp.Age.RegisterCode code 2437 := by
  refine ⟨?_, ?_, ?_, ?span, fun _ => rfl, ?_, ?_⟩
  case span => intro shadow; cases shadow <;> as_aux_lemma => exact fun _ _ => rfl
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
