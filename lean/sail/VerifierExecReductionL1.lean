import RegScript.RV.Verifier.Indexed
import ExecReductionL1Code

/-! Check the L1 broadcast, sixteen-byte loop and tail against the linked image. -/
namespace RegScript.RV64.SailProof

open Verifier BaseOp.ReductionLoop

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem reduction_l1 : L1Code code 4483 := by
  constructor
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro full op w; cases full <;> rfl
  · intro op w; rfl
  · intro w; rfl
  · intro w; rfl
  · intro op w; rfl
  intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
