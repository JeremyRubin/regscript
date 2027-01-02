import RegScript.RV.Verifier.Indexed
import ExecSliceRangeCode
import VerifierLeaf

/-! Check the scalar range guards and padding at the release site. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_range_code : SliceOp.RangeCode code 4153 := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl


run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
