import Verifier
import ExecSliceEntryCode

/-! The release packed slice frame and reader calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_entry_code : SliceOp.EntryCode code 4964 3198 := by
  constructor
  · constructor <;> intro op w <;> rfl
  all_goals intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
