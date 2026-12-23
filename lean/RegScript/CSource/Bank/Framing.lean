import RegScript.CSource.Bank.ExecutionFields
import RegScript.CSourceBankScan
import RegScript.CSource.Header.Dispatch

namespace RegScript.CSource.DeclaredBankOps
open HeaderDispatch (fields)

/-- The scan predicates and the execution enum agree on the bank,
optional age and unread suffix, including failure on malformed bytes. -/
theorem same_operands {bindings : Bytes} (dst kind : Nat) (wire : Bytes) (nibble : dst < 16)
    (low : fields.firstBank ≤ kind) (high : kind ≤ fields.lastBank) :
    executionOperands bindings dst kind wire = BankScan.operands bindings dst kind wire (Reader.start wire) := by
  rw [BankScan.operands_eq (Reader.start_live wire) _ _ nibble,Reader.start_unread]
  exact executionOperands_eq dst kind wire low high

end RegScript.CSource.DeclaredBankOps
