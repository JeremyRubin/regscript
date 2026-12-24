import VerifierPolicy
import WalkPolicyCall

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

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
