import ExecJoinBitsWordsCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind both JOIN_BITS word conversions, including their zero-length exits. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem join_bits_words : BaseOp.JoinWords code 4483 := by
  constructor <;> constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
