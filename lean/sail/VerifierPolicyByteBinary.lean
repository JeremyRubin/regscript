import ExecPolicyByteBinaryCode
import VerifierExecPolicy

/-! Bind both padded reads, the three bitwise paths and the shared
  loop latch to the linked policy image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_byte_binary : PolicyOp.ByteOp.BinaryCode code 4778 := by
  constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
