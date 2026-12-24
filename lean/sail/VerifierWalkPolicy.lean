import VerifierPolicy
import WalkEffectScan
import WalkPolicyKind

/-! Link the walker to the policy scanner. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_sites : WalkBatch.PolicySites text rodata dataAddress walkStart
    (walkStart+679) baseSite.byte policyCompact baseSite.take := by
  refine ⟨policy_scan, walk_scan_exit, ⟨?_, by decide +kernel⟩, ?_, ?_,
    ⟨?_, by decide +kernel⟩, WalkBatch.policyReturn_jump walk_scan_exit ?_,
    ⟨?_, by decide +kernel⟩, WalkBatch.policyReturn_jump walk_scan_exit ?_⟩
  all_goals first | (intro op w; rfl) | (intro w; rfl)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_effect :
    WalkBatch.Effect.Scanner text rodata dataAddress walkStart (walkStart+679)
      baseSite.byte policyCompact baseSite.take batchId := by
  refine ⟨policy_sites, walk_batch_branch, ⟨?_, ?_⟩, ?_⟩
  · intro op w; rfl
  · intro op w; rfl
  intro domain m rom
  exact WalkBatch.Effect.Table.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem ordinary_kind : WalkBatch.Selector.Code code walkStart baseSite.byte (walkStart+168) 23 := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro op w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_kind : WalkBatch.Selector.Code code walkStart baseSite.byte (walkStart+270) 8 := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro op w; rfl
  · intro w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
