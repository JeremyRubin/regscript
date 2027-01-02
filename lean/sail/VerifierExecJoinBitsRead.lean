import ExecJoinBitsReadCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Check the JOIN_BITS packed reads, selector calls and lengths. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem join_bits_read : BaseOp.JoinRead code 4483 2548 3595 := by
  constructor
  all_goals try apply BaseOp.ByteCall.mk
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) |
    (rw [Indexed.direct_eq]; rfl) | decide

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
