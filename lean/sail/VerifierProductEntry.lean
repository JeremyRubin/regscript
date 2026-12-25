import Verifier
import ExecProductEntryCode

/-! The release packed-product frame, high destinations and debit. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem product_entry : ProductOp.EntryCode code 6065 3216 := by
  constructor
  · constructor <;> intro op w <;> rfl
  all_goals intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
