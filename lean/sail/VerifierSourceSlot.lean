import VerifierSource
import SourceSlotCode

/-! Bind the slot lookup and return in rs_source. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem source_slots : SourceOp.SlotCode code 3281 := by
  constructor
  · intro loop op w; cases loop <;> rfl
  · intro loop op w; cases loop <;> rfl
  · intro loop op w; cases loop <;> rfl
  · intro loop op w; cases loop <;> rfl
  all_goals intro op w; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
