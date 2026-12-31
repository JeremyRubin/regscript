import PolicyConstCode
import VerifierExecPolicy
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind the literal handler and both reader calls to the linked image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_const_code : PolicyOp.Const.Code code 5333 2405 2318 := by
  constructor <;> intros <;>
      first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_const_linked :
    PolicyOp.Const.Linked text rodata dataAddress 5333 2405 2318 := by
  refine ⟨policy_const_code, compact_leaf, take_leaf, ?_⟩
  intro domain m rom
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
