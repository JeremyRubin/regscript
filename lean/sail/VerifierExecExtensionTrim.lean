import VerifierExecExtensionWord
import ExecExtensionTrimCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem extension_trim : ExtensionOp.Trim.Code code 7857 4903 := by
  constructor
  case pop => intro op w; rw [Indexed.replay_eq]; rfl
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

theorem extension_trim_route : ExtensionOp.Trim.Route code extensionPC 7857 := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
