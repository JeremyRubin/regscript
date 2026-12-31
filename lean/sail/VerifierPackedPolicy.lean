import VerifierWalkPolicy
import VerifierWalkLong
import VerifierWalkBank
import WalkPolicyScan
import VerifierExtended

/-! Check the packed POLICY dispatcher and its selected readers. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_policy_switch : WalkBatch.PackedPolicy.Switch code walkStart := by
  constructor
  all_goals rw [Indexed.replay_eq]; intros; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_policy :
    WalkBatch.PackedPolicy.Reader text rodata dataAddress walkStart
      policyStart baseSite.byte policyCompact baseSite.take (walkStart+581) := by
  refine ⟨policy_sites, walk_long, ⟨_, _, _, walk_bank⟩, packed_kind, packed_policy_switch,
    ?_, walk_take, ⟨_, verifier_extended⟩, ?_⟩
  · constructor
    all_goals rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; intros; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
