import RegScript.RV.Verifier.Indexed
import VerifierExecBankFrame
import ExecBankResidentCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_resident : BankOp.ResidentCode code 2548 := by
  constructor <;> intro front op w <;> cases front <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
