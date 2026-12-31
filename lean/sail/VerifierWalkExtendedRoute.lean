import WalkExtendedRoute
import VerifierExecExtension
import VerifierWalkSwitch
import VerifierLeaf

/-! Link both call sites, the selector branches and the NULL-output skip. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Extended

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem extended_common : Common code walkStep extensionPC 2336 2318 := by
  constructor
  · exact extension_layout
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl)

theorem extended_shared : Shared text walkStep extensionPC 2336 2318 :=
  ⟨walk_scan_exit, byte_leaf, take_leaf, extended_common⟩

theorem extended_route : Route code extensionPC := by
  constructor <;> rw [Indexed.replay_eq] <;> intros <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
