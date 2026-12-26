import VerifierExecBankResident
import ExecBankPushCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_push : BankOp.PushCode code 2437 3197 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, fun _ => rfl⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
