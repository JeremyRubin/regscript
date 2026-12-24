import VerifierPolicyVerify
import ExecPolicyUnaryRun

/-! Check the TRUTH and NOT table slots and call to put_bool in
  the same image as the shared VERIFY scan and operand reader. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem policy_unary_target :
    Replay.callTarget code (6361+960) = some (address 7621) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_unary_code : PolicyOp.Unary.Code code 6361 7621 := by
  refine ⟨?_, ?_, ?_, policy_unary_target, by decide, ?_⟩ <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_unary_linked :
    PolicyOp.Unary.Linked text rodata dataAddress 6361 4423 4268 7621 := by
  refine ⟨⟨policy_verify_code, operand_code, policy_verify_target⟩, policy_unary_code, ?_, ?_⟩
  all_goals
    intro domain m rom
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
