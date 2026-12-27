import ExecBankReadCode
import VerifierExecBankWrite

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_read : BankOp.Read.Code code 2437 2950 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro op w <;> rfl
  · constructor <;> intro op w <;> rfl
  · constructor <;> intro op w <;> rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
