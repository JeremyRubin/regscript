import ExecPolicyUnpackCode
import VerifierExecPolicy

/-! Check both unsigned byte orders, the signed round trip and
  the debit and write_word call against the linked policy code. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem policy_unpack_code : PolicyOp.Unpack.Code code 6361 7644 7695 6337 := by
  constructor
  · intro w; rfl
  · constructor <;> intros <;> rfl
  · constructor <;> intros <;> rfl
  constructor <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
