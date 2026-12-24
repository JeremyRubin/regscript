import VerifierPackedPolicy
import VerifierWalkIf
import WalkDirectoryCode

/-! The linked packed preflight step and both inlined scan loops. -/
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

def routineScanSite : Nat := 850

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem routine_measure : WalkBatch.Preflight.Measure code routineScanSite := by
  constructor
  · intro op w; rfl
  · exact ⟨by intro op w; rfl⟩
  · intro op w; rfl
  · exact ⟨by intro op w; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem routine_loop : WalkBatch.Preflight.RoutineLoop code routineScanSite walkStart := by
  constructor
  · exact ⟨by intro op w; rfl, by decide +kernel⟩
  · exact routine_measure
  · intro w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem routine_scan : WalkBatch.Preflight.RoutineCode code routineScanSite walkStart :=
  ⟨routine_loop, by intro op w; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem directory_loop : WalkBatch.Preflight.DirectoryLoop code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
