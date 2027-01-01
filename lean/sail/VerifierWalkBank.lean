import VerifierWalkBase
import WalkBankScan

/-! Bind the packed bank reader and its callees on the release layout. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_entry : WalkBatch.Bank.Entry code walkStart (walkStart+859) := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_code : WalkBatch.Bank.Code code (walkStart+859) baseSite.byte baseSite.take 2357 := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · exact ⟨by intro op w; rw [Indexed.replay_eq]; rfl,
      by rw [Indexed.direct_eq]; rfl, by intro w; rw [Indexed.replay_eq]; rfl⟩
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · exact ⟨by intro op w; rw [Indexed.replay_eq]; rfl,
      by rw [Indexed.direct_eq]; rfl, by intro w; rw [Indexed.replay_eq]; rfl⟩
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_relative : WalkBatch.Bank.Relative code (walkStart+859) 2357 2507 := by
  constructor
  · exact ⟨by intro op w; rw [Indexed.replay_eq]; rfl,
      by rw [Indexed.direct_eq]; rfl, by intro w; rw [Indexed.replay_eq]; rfl⟩
  · exact ⟨by intro op w; rw [Indexed.replay_eq]; rfl,
      by rw [Indexed.direct_eq]; rfl, by intro w; rw [Indexed.replay_eq]; rfl⟩
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · decide +kernel
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

theorem walk_bank :
    WalkBatch.Bank.Reader text walkStart (walkStart+859) baseSite.byte baseSite.take 2357 2507 :=
  ⟨bank_entry, bank_code, bank_relative, base_scan.byte, base_scan.take, uleb_leaf,
    ⟨_, batch_cursor⟩, walk_scan_exit⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
