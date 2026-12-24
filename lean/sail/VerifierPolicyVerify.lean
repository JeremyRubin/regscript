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
theorem policy_verify_code : PolicyOp.VerifyCode code 6361 4423 := by
  constructor <;> intros <;> first | rfl | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_verify_target {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain 0x1b078 rodata m) :
    PolicyOp.Target domain m 6361 19 207 := by
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
