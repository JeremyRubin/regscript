import ExecPolicyByteBinaryCode
import RegScript.RV.Verifier.Code

/-! Bind all three prefix loops and both libc tail calls to the
  linked policy image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_byte_binary : PolicyOp.ByteOp.BinaryCode code 4960 := by
  constructor
  case path =>
    intro kind binary
    cases kind with
    | invert | reverse => contradiction
    | xor | and => constructor <;> intros <;> rfl
    | or =>
      constructor
      case exit => intro h; exact (h rfl).elim
      all_goals intros; rfl
  all_goals intros; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
