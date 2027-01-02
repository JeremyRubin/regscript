import RegScript.RV.Verifier.Indexed
import ExecBankReadCode
import VerifierExecBankWrite

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_read : BankOp.Read.Code code 2751 3264 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl
  · constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl
  · constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  intro op w; rw [Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
