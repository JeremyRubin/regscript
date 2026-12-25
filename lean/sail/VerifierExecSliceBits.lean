import Verifier
import ExecSliceBitsCode

/-! Bind both field paths and the bit slice loop to rs_packed_slice. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_bits_code : SliceOp.BitsCode code 4964 := by
  constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
