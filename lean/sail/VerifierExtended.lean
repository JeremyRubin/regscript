import VerifierWalkExtendedSimple
import WalkExtendedReader

/-! Link every stream field and the two extension entry points. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Extended

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem extended_stream : WalkBatch.Extended.Stream code extensionPC 2345 := by
  constructor
  all_goals try apply ByteCall.mk
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl)

theorem verifier_extended : WalkBatch.Extended.Reader text walkStep extensionPC 2345 2327 :=
  ⟨extended_shared, extended_route, extended_simple, extended_stream⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
