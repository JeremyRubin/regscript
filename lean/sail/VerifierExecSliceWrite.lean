import RegScript.RV.Verifier.Indexed
import ExecSliceWriteCode
import VerifierLeaf

/-! Bind both packed slice sources to rs_write_value in the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_write_code : SliceOp.WriteCode code 4153 3320 := by
  constructor
  all_goals first
    | (intro op w; rw [Indexed.replay_eq]; rfl)
    | (intro w; rw [Indexed.replay_eq]; rfl)
    | (rw [Indexed.direct_eq]; rfl)
    | decide +kernel


run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
