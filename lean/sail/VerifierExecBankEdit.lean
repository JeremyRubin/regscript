import ExecBankEdit
import VerifierExecBankEditCall
import VerifierExecBankEditRead
import VerifierExecBankResident
import VerifierExecBankStore
import VerifierExecBankCell

/-! BWRITE and PUSHFRONT use the same linked helper for the physical store. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_edit : BankOp.EditCode code 2437 3100 3141 :=
  ⟨bank_edit_read,bank_resident,bank_read_cell,bank_replace_fee,bank_front_fee,
    bank_replace,bank_front,bank_store,bank_edit_return⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
