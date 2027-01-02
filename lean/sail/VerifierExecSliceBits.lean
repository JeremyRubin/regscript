import RegScript.RV.Verifier.Indexed
import Verifier
import ExecSliceBitsCode

/-! Bind both field paths and the bit slice loop to rs_packed_slice. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem slice_bits_code : SliceOp.BitsCode code 4153 := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl


run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
