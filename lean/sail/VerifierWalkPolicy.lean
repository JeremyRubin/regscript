import VerifierWalkSwitch
import VerifierPolicy
import WalkEffectScan
import WalkPolicyKind

/-! Link the walker to the policy scanner. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_sites : WalkBatch.PolicySites text rodata dataAddress walkStart
    policyStart baseSite.byte policyCompact baseSite.take := by
  refine ⟨policy_scan, walk_scan_exit, ⟨?_, ?_⟩, WalkBatch.policyReturn_jump walk_scan_exit ?_, ⟨?_, ?_⟩, WalkBatch.policyReturn_jump walk_scan_exit ?_,
    ⟨?_, ?_⟩, WalkBatch.policyReturn_jump walk_scan_exit ?_⟩
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · rw [show loadLinked text 0 = code from rfl, Indexed.direct_eq]; rfl
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_effect :
    WalkBatch.Effect.Scanner text rodata dataAddress walkStart policyStart
      baseSite.byte policyCompact baseSite.take batchId := by
  refine ⟨policy_sites, walk_batch_branch, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · constructor
    all_goals rw [show loadLinked text 0 = code from rfl]
    all_goals first | (rw [Indexed.replay_eq]; intros; rfl) | (rw [Indexed.direct_eq]; rfl)
  intro domain m rom
  exact WalkBatch.Effect.Table.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_kind : WalkBatch.Selector.Code code walkStart baseSite.byte (walkStart+241) 16 := by
  refine ⟨?_, by rw [Indexed.direct_eq]; rfl, ?_⟩
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
