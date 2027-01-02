import RegScript.RV.Verifier.Indexed
import ExecSlicePadCode
import VerifierLeaf

/-! Bind the slice padding and byte-copy calls to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_pad_code : SliceOp.PadCode code 4153 := by
  constructor
  all_goals first
    | (intro op w; rw [Indexed.replay_eq]; rfl)
    | (intro w; rw [Indexed.replay_eq]; rfl)
    | (rw [Indexed.direct_eq]; rfl)
    | decide +kernel


run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
