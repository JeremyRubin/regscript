import VerifierLeaf
import VerifierFetch
import RegScript.RV.Verifier.Indexed
import WalkDescriptorScan

/-! Check both copies of the descriptor reader and its call targets. -/
namespace RegScript.RV64.SailProof

open Verifier

def routineScanSite : Nat := 774

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_calls : WalkBatch.Preflight.FieldCalls code routineScanSite 2348 2336 := by
  constructor
  · rw [Indexed.replay_eq]
    intro p first; cases p <;> cases first <;> intros <;> rfl
  · rw [Indexed.direct_eq]
    intro p first; cases p <;> cases first <;> rfl
  · rw [Indexed.replay_eq]
    intro p first; cases p <;> cases first <;> intros <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_tags : WalkBatch.Preflight.TagCode code routineScanSite := by
  constructor
  all_goals rw [Indexed.replay_eq]; intros; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_extensions : WalkBatch.Preflight.ExtensionCode code routineScanSite := by
  constructor
  all_goals rw [Indexed.replay_eq]; intro first op w; cases first <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_masks : WalkBatch.Preflight.MaskCode code routineScanSite := by
  constructor
  all_goals rw [Indexed.replay_eq]
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_code : WalkBatch.Preflight.DescriptorCode text routineScanSite :=
  ⟨verifier_image, ⟨_, _, descriptor_calls, uleb_leaf, byte_leaf⟩,
    descriptor_tags, descriptor_extensions, descriptor_masks⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_loop : WalkBatch.Preflight.DescriptorLoop code routineScanSite := by
  constructor
  all_goals rw [Indexed.replay_eq]; intros; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
