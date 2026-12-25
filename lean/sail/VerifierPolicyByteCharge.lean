import VerifierExecPolicy
import ExecPolicyByteChargeCode

/-! Check the common byte operation charge and dispatch against the
  release policy block. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_byte_charge_code : PolicyOp.ByteOp.ChargeCode code 6361 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
