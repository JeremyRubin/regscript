import RegScript.RV.Verifier.Indexed
import Verifier
import ExecSliceEntryCode

/-! The release packed slice frame and reader calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_entry_code : SliceOp.EntryCode code 4153 2530 := by
  constructor
  · constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl
  all_goals first
    | (intro op w; rw [Indexed.replay_eq]; rfl)
    | (rw [Indexed.direct_eq]; rfl)


run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
