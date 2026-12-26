import VerifierPushCopy
import PushRun

/-! Complete linked bank-zero push code certificate. -/
namespace RegScript.RV64.SailProof

open Verifier

theorem push_code : PushOp.Code code 3197 :=
  ⟨push_select, push_width, push_slot, push_length, push_copy, push_commit⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
