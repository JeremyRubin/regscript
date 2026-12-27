import VerifierPushCommit
import PushCopy

/-! Check the linked zero-length branch and payload call. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem moveCall : Replay.callTarget code (3197+63) = some (address 49154) := by
  decide +kernel

theorem push_copy : PushOp.CopyCode code 3197 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · exact moveCall

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
