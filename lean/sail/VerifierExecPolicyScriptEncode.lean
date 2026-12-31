import VerifierFetch
import ExecPolicyScriptEncode
import VerifierExecPolicyScriptEncodeCode

/-! The linked script number writer implements encodeBits. -/
namespace RegScript.RV64.SailProof

open Verifier

theorem policy_script_encode : PolicyOp.Unpack.Encode text 6521 :=
  policy_script_encode_code.run verifier_image

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
