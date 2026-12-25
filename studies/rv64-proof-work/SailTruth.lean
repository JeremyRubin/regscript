import SailCall
import WalkTruthHandler
import SourceRegisterView
import SourceSlotCode

/-! Check the source selector and execution-mode IF against the linked image. -/
namespace RegScript.RV64.SailProof

open Replay

noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem source_code : SourceOp.Code code 4268 := by
  constructor <;> intros <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem source_registers : SourceOp.RegisterCode code 4268 := by
  constructor <;> intros <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem source_banks : SourceOp.BankCode code 4268 := by
  constructor <;> intros <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem source_slots : SourceOp.SlotCode code 4268 := by
  constructor <;> intros <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem source_data : SourceOp.Data rodata := by
  constructor <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_truth : WalkBatch.Conditional.TruthCode code walkStart 4268 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · decide +kernel
  all_goals intros; rfl

set_option maxRecDepth 65536 in
theorem exec_if : WalkBatch.Conditional.Execution text walkStart baseSite.byte policyCompact 4268 :=
  ⟨walk_if, if_truth, source_code⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
