import ExecExtensionWordCode
import VerifierExecExtension

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem extension_word : ExtensionOp.Word.Code code 4912 2345 3392 := by
  constructor
  case number => constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl
  case pop => intro op w; rw [Indexed.replay_eq]; rfl
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
