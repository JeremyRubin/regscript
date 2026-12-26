import VerifierPushLength
import PushCommit

/-! Bind the count reload and commit to linked deque_push. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem push_commit : PushOp.CommitCode code 3197 := by
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
