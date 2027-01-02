import VerifierExecPolicy
import ExecPolicyByteDispatchCode
import RegScript.RV.Verifier.Indexed

/-! Check the common byte operation width and dispatch against the
  release policy block. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_byte_dispatch_code : PolicyOp.ByteOp.DispatchCode code 5342 := by
  constructor <;> intro op w <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
