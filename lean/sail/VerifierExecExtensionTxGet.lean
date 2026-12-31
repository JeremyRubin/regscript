import VerifierExecExtensionWord
import ExecExtensionTxGetCode

namespace RegScript.RV64.SailProof

noncomputable section

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem extension_txget : ExtensionOp.TxGet.Code code 7924 4903 3108 := by
  constructor
  case pop => intro op w; rw [Indexed.replay_eq]; rfl
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

theorem extension_txget_route : ExtensionOp.TxGet.Route code extensionPC 7924 := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
