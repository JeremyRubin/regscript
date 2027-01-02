import VerifierWalkExtendedSimple
import WalkExtendedReader
import WalkUnaryScanCode

/-! Link every stream field and the two extension entry points. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Extended

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem extended_stream : WalkBatch.Extended.Stream code extensionPC 2548 := by
  constructor
  all_goals try apply ByteCall.mk
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl)

theorem unary_code : WalkBatch.Unary.Code code walkStep := by
  constructor <;> rw [Indexed.replay_eq] <;> intros <;> rfl

theorem unary_scan_code : WalkBatch.Unary.ScanCode code walkStep 2548 := by
  constructor
  · exact unary_code
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl)

theorem verifier_extended : WalkBatch.Extended.Reader text walkStep extensionPC 2548 2530 :=
  ⟨extended_shared, extended_route, extended_simple, extended_stream⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
