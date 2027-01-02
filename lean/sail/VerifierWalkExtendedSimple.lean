import WalkExtendedSimple
import VerifierWalkExtendedRoute

/-! Check operand reads, success and invalid exits against the linked program. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Extended

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem extended_simple : Simple code extensionPC 2345 := by
  constructor
  all_goals try apply ByteCall.mk
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
