import VerifierWalkSwitch
import WalkAluScan

/-! Bind rs_packed_alu to the linked walk and byte reader. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Grouped

def aluSite : Nat := 6468

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_alu_code : Code code walkStart aluSite baseSite.byte := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w scan
    rw [Indexed.replay_eq]
    change (Trace.read 1 (rv.plus (w 2) 39) fun x =>
      .read 1 (rv.plus (w 2) 38) fun y =>
        if w 18 ≠ 0 then .tail (address (aluSite+78)) (classified rv w x y)
        else .tail (address (aluSite+30)) (classified rv w x y)) = _
    simp only [if_pos scan]
  · intro op w; rw [Indexed.replay_eq]; rfl

theorem walk_alu : WalkBatch.Grouped.Reader text walkStart aluSite baseSite.byte :=
  ⟨walk_alu_code, walk_scan_exit, base_scan.byte⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
