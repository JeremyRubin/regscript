import ExecPolicyPackReadCode
import VerifierExecPolicy

/-! Bind both conversion branches to the release operand and byte calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem policy_pack_read : PolicyOp.Pack.ReadCode code 5109 3688 2472 := by
  refine ⟨?_, fun _ => rfl, fun _ _ => rfl, by decide +kernel, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl⟩
  constructor <;> intros <;> first | rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
