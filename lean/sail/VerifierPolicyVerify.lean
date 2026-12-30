import VerifierSourceOperand
import ExecPolicyRun
import ExecPolicyVerifyCode

/-! Match the VERIFY jump-table entry and policy handler. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_verify_code : PolicyOp.VerifyCode code 4960 3539 := by
  constructor
  case loop => constructor; intros; rfl
  all_goals intros; first | rfl | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_verify_target {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain 0x19800 rodata m) :
    PolicyOp.Target domain m 4960 19 142 := by
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
