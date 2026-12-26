import VerifierExecBankFrame
import ExecBankPopCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem lookup : BankOp.Pop.LookupCode code 2437 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem spans : BankOp.Pop.SpanCode code 2437 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem commit : BankOp.Pop.CommitCode code 2437 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem bank_pop : BankOp.Pop.Code code 2437 := ⟨lookup, spans, commit⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
