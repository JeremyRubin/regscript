import VerifierLeaf
import VerifierFetch
import WalkDescriptorScan

/-! Check both copies of the descriptor reader and its call targets. -/
namespace RegScript.RV64.SailProof

open Verifier

def routineScanSite : Nat := 774

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_calls : WalkBatch.Preflight.FieldCalls code routineScanSite 2246 2234 := by
  constructor
  · intro p first; cases p <;> cases first
    all_goals as_aux_lemma => exact fun _ _ => rfl
  · intro p first; cases p <;> cases first <;> decide +kernel
  · intro p first; cases p <;> cases first
    all_goals as_aux_lemma => exact fun _ => rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_tags : WalkBatch.Preflight.TagCode code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_extensions : WalkBatch.Preflight.ExtensionCode code routineScanSite := by
  constructor
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_masks : WalkBatch.Preflight.MaskCode code routineScanSite := by
  constructor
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
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
