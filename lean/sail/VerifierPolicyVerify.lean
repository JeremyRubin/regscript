import VerifierSourceOperand
import ExecPolicyRun
import ExecPolicyVerifyCode
import RegScript.RV.Verifier.Indexed

/-! Match the VERIFY jump-table entry and policy handler. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_verify_code : PolicyOp.VerifyCode code 5342 3561 := by
  constructor
  case loop => constructor; intros; simp only [Indexed.replay_eq] <;> rfl
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq] | decide +kernel
  all_goals rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_verify_target {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain 0x1b658 rodata m) :
    PolicyOp.Target domain m 5342 19 146 := by
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
