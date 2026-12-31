import RegScript.RV.Verifier.Indexed
import ExecPolicyByteUnaryCode

/-! Bind INVERT and BYTEREV to the linked rs_policy_op body. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_byte_unary : PolicyOp.ByteOp.UnaryCode code 5333 := by
  constructor <;> constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
