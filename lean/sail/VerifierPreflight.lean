import VerifierPackedPolicy
import VerifierWalkIf
import WalkPreflightMain

/-! The linked packed preflight step and the inlined main scan. -/
namespace RegScript.RV64.SailProof

open Verifier

theorem walk_preflight : WalkBatch.Preflight.Code text rodata dataAddress walkStart :=
  ⟨⟨walk_headers, ⟨_, walk_scan⟩, ⟨_, _, _, _, walk_operands⟩,
    ⟨_, _, walk_constant⟩, ⟨_, _, _, _, _, walk_effect⟩,
    ⟨_, _, _, _, _, walk_policy⟩, ⟨_, walk_repeat⟩⟩,
    ⟨_, _, walk_if⟩, walk_continuations⟩

def mainScanSite : Nat := 883

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main_loop : WalkBatch.Preflight.MainLoop code mainScanSite walkStart := by
  constructor
  · exact ⟨by intro op w; rfl, by decide +kernel⟩
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main_scan : WalkBatch.Preflight.Main code mainScanSite walkStart :=
  ⟨main_loop, by intro op w; rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
