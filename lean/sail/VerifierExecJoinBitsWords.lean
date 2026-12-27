import ExecJoinBitsWordsCode
import VerifierLeaf

/-! Bind both JOIN_BITS word conversions, including their zero-length exits. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem join_bits_words : BaseOp.JoinWords code 3851 := by
  constructor <;> constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
