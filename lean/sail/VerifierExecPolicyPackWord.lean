import ExecPolicyPackWordCode
import RegScript.RV.Verifier.Indexed

/-! Bind PACK and its script-number call to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pack_word : PolicyOp.Pack.WordCode code 5342 6604 := by
  constructor <;> intros <;>
      first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
