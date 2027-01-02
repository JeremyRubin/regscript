import VerifierWalkRepeat
import WalkLoopScan
import WalkLoopRun
import BaseScan

/-! Instantiate the packed header paths at the release rs_walk_step. -/
namespace RegScript.RV64.SailProof

open Verifier

def baseSite : Base.Site := ⟨walkStart+972, batchId.reader, 2530⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_select : Base.Select code baseSite := by
  constructor
  · intro op v; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_pop : Link.Epilogue code (baseSite.start+49) 32 Base.slots := by
  intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_fixed : Base.Fixed code baseSite := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_widths {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : Base.Widths domain m :=
  Base.Widths.of_rodata rom (by decide +kernel) (by
    unfold Base.width
    rw [CSource.BaseScan.widths]
    decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_skip : Base.Skip code baseSite := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_join : Base.VectorCode code baseSite 8 0 14 := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · constructor
    · constructor
      · intro op w; rw [Indexed.replay_eq]; rfl
      · rw [Indexed.direct_eq]; rfl
      · intro w; rw [Indexed.replay_eq]; rfl
    · intro op w; rw [Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_chain : Base.VectorCode code baseSite 21 4 15 := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · constructor
    · constructor
      · intro op w; rw [Indexed.replay_eq]; rfl
      · rw [Indexed.direct_eq]; rfl
      · intro w; rw [Indexed.replay_eq]; rfl
    · intro op w; rw [Indexed.replay_eq]; rfl

theorem base_scan : Base.Scanner text rodata dataAddress baseSite :=
  ⟨base_select, base_fixed, base_skip, base_join, base_chain,
    byte_leaf, take_leaf, base_pop, base_widths⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
