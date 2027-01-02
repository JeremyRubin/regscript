import VerifierPolicyVerify
import ExecPolicyUnaryRun
import RegScript.RV.Verifier.Indexed

/-! Check the NOT table slot and call to put_bool in
  the same image as the shared VERIFY scan and operand reader. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem policy_unary_target :
    Replay.callTarget code (5342+1041) = some (address 6451) := by
  rw [Indexed.direct_eq] <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_unary_code : PolicyOp.Unary.Code code 5342 6451 := by
  refine ⟨?_, ?_, policy_unary_target, by decide, ?_⟩ <;> intro op w <;> simp only [Indexed.replay_eq] <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_unary_linked :
    PolicyOp.Unary.Linked text rodata dataAddress 5342 3561 3392 6451 := by
  refine ⟨⟨policy_verify_code, operand_code, policy_verify_target⟩, policy_unary_code, ?_⟩
  intro domain m rom
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
