import ExecPolicyScriptDecode
import VerifierFetch
import VerifierExecPolicyScriptDecodeCode

/-! The linked script number reader implements decodeBits. -/
namespace RegScript.RV64.SailProof

open Verifier

theorem policy_script_decode : PolicyOp.Unpack.Decode text 6470 :=
  policy_script_decode_code.run verifier_image

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
