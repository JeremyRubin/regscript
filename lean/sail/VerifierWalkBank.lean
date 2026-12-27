import VerifierWalkBase
import WalkBankScan

/-! Bind the packed bank reader and its callees on the release layout. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_entry : WalkBatch.Bank.Entry code walkStart (walkStart+1046) := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_code : WalkBatch.Bank.Code code (walkStart+1046) baseSite.byte baseSite.take 2246 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_relative : WalkBatch.Bank.Relative code (walkStart+1046) 2246 2396 := by
  constructor
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · intro op w; rfl
  · decide +kernel
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl

theorem walk_bank :
    WalkBatch.Bank.Reader text walkStart (walkStart+1046) baseSite.byte baseSite.take 2246 2396 :=
  ⟨bank_entry, bank_code, bank_relative, base_scan.byte, base_scan.take, uleb_leaf,
    ⟨_, batch_cursor⟩, walk_scan_exit⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
