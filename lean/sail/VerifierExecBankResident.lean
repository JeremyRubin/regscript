import VerifierExecBankFrame
import ExecBankResidentCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_resident : BankOp.ResidentCode code 2437 := by
  constructor <;> intro front op w <;> cases front <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
