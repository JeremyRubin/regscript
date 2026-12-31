import RegScript.RV.Verifier.Indexed
import VerifierLeaf
import ExecBankFrame

/-! The linked bank dispatcher and its two exits use the same spill layout. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_layout : BankOp.Layout code 2539 := by
  constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
