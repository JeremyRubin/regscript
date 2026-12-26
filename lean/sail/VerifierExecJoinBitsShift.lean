import ExecJoinBitsShiftCode
import VerifierLeaf

/-! Check the JOIN_BITS overflow branches and write_uint call in the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem join_bits_shift_code : BaseOp.JoinBitsShift code 3851 4456 := by
  constructor <;> intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
