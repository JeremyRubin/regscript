import VerifierWalkBase
import WalkConstantScan

/-! Link the literal dispatch and the active SPECSTR selector. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_constant :
    WalkBatch.Constant.Reader text walkStart 2617 baseSite.take := by
  refine ⟨?_, compact_leaf, walk_take⟩
  constructor
  all_goals try rw [show loadLinked text 0 = code from rfl] <;>
    first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl)
  all_goals decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
