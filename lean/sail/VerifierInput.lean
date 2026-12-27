import VerifierPooled
import InputFinish

/-! Check verify_input's return against the linked release image. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_return : Input.ReturnCode code inputBase := by
  intro op w
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_decision : Input.DecisionCode code inputBase := by
  constructor <;> intros <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_copy : Input.CopyCode code inputBase := by
  intro op w
  rfl

theorem input_epilogue : Input.Epilogue code inputBase :=
  ⟨input_decision, input_copy, input_return⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_workspace : Input.WorkspaceCode code 2195 := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_resume : Input.ResumeCode code inputBase 2195 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, by decide +kernel⟩

theorem input_finish : Input.FinishCode code inputBase 2195 :=
  ⟨input_resume, input_workspace, input_epilogue⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
