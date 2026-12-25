import ExecBankCellCode
import VerifierLeaf

/-! The linked out-of-line register reader on the clean slot path. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_read_cell : BankOp.ReadCellCode code 4073 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
