import VerifierWalkPolicy
import VerifierWalkLong
import VerifierWalkBank
import WalkPolicyScan

/-! Check the packed POLICY dispatcher and its selected readers. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_policy_switch : WalkBatch.PackedPolicy.Switch code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  all_goals intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_policy :
    WalkBatch.PackedPolicy.Reader text rodata dataAddress walkStart
      (walkStart+774) baseSite.byte policyCompact baseSite.take (walkStart+568) := by
  refine ⟨policy_sites, walk_long, ⟨_, _, _, walk_bank⟩, packed_kind, packed_policy_switch,
    ?_, walk_take, ?_⟩
  · constructor
    · intro w; rfl
    all_goals intro op w; rfl
  · intro w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
