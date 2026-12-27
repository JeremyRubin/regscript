import ExecPolicyByteWriter
import PolicyDataRelease

/-! Match the byte loops' transfer to the shared rs_write_value call. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_byte_writer_code : PolicyOp.ByteOp.WriterCode code 4778 := by
  intro op w
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
