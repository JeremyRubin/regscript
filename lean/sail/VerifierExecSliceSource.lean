import RegScript.RV.Verifier.Indexed
import ExecSliceSource
import VerifierLeaf

/-! Check the source ABI and direct call in the linked slice. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_source_code : SliceOp.SourceCode code 4153 3595 := by
  constructor
  all_goals first
    | (intro op w; rw [Indexed.replay_eq]; rfl)
    | (intro w; rw [Indexed.replay_eq]; rfl)
    | (rw [Indexed.direct_eq]; rfl)
    | decide +kernel


run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
