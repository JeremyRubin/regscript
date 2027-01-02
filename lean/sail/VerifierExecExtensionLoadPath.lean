import VerifierExecExtensionTxGet
import ExecExtensionLoadPathCode

namespace RegScript.RV64.SailProof

noncomputable section

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem extension_loadpath : ExtensionOp.LoadPath.Code code extensionPC 2548 5263 := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
