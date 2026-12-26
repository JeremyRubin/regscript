import ExecSliceWriteCode
import VerifierLeaf

/-! Bind both packed slice sources to rs_write_value in the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_write_code : SliceOp.WriteCode code 3623 3006 := by
  constructor <;> intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
