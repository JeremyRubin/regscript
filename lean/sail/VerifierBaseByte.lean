import RegScript.RV.Verifier.Indexed
import VerifierLeaf
import ExecBaseByteCode

/-! Verify the READ, DIGITS and SIGHASH byte calls and the
  branches which handle a missing operand in the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem base_op_byte : BaseOp.ByteCode code 4178 2345 := by
  constructor
  · refine ⟨?_, ?_⟩
    · rw [Indexed.replay_eq]; intros; rfl
    rw [Indexed.direct_eq]; rfl
  · refine ⟨?_, ?_⟩
    · rw [Indexed.replay_eq]; intros; rfl
    rw [Indexed.direct_eq]; rfl
  · refine ⟨?_, ?_⟩
    · rw [Indexed.replay_eq]; intros; rfl
    rw [Indexed.direct_eq]; rfl
  all_goals rw [Indexed.replay_eq]; intros; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
