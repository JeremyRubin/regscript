import RegScript.RV.Verifier.Indexed
import VerifierExecBankFrame
import ExecBankPopCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem lookup : BankOp.Pop.LookupCode code 2751 := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

private theorem spans : BankOp.Pop.SpanCode code 2751 := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

private theorem commit : BankOp.Pop.CommitCode code 2751 := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

theorem bank_pop : BankOp.Pop.Code code 2751 := ⟨lookup, spans, commit⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
