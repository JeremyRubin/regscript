import VerifierExecBankResident
import ExecBankPushCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_push : BankOp.PushCode code 3453 4184 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | intro alu w; rfl | intro w; rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
