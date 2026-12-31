import ExecPolicyScriptEncodeCode
import RegScript.RV.Verifier.Indexed

/-! Check the encoding helper against its linked machine words. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_script_encode_code : PolicyOp.ScriptEncode.Code code 6521 := by
  constructor <;> intros <;> simp only [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
