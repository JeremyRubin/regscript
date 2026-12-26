import VerifierWalkBase
import WalkConstantScan

/-! Link both packed constant paths to the CompactSize leaf. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_constant :
    WalkBatch.Constant.Reader text walkStart 2303 baseSite.take := by
  refine ⟨?_, compact_leaf, walk_take⟩
  constructor
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
