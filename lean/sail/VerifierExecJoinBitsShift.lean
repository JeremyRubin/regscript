import ExecJoinBitsShiftCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Check the JOIN_BITS overflow branches and write_uint call in the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem join_bits_shift_code : BaseOp.JoinBitsShift code 4483 5232 := by
  constructor
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) |
    (rw [Indexed.direct_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
