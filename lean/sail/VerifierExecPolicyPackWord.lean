import ExecPolicyPackWordCode
import VerifierFetch

/-! Bind PACK and its script-number call to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pack_word : PolicyOp.Pack.WordCode code 4957 6096 := by
  constructor <;> intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
