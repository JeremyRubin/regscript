import ExecBankWrite
import VerifierLeaf

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_write : BankOp.WriteCode code 3453 4027 := by
  exact ⟨by decide +kernel, fun _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
