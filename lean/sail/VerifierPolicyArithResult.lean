import ExecPolicyArithResultStores
import ExecPolicyArithResultDispatch
import VerifierExecPolicy

/-! Check the secondary policy dispatch and the four expression
  results against the released text and inline target table. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem policy_arith_dispatch :
    PolicyOp.Arith.Dispatch code rodata dataAddress 6361 := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro domain m rom kind simple
  rcases simple with rfl | rfl | rfl | rfl <;>
    exact PolicyOp.Arith.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

theorem policy_arith_result : PolicyOp.Arith.ResultCode code rodata dataAddress 6361 := by
  refine ⟨policy_arith_dispatch, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl,
    ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
