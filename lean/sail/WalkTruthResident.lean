import WalkTruthHandler
import WalkLoopResident

/-! An IF pushes a zero-visit frame and preserves all enclosing
  frames and ordinals, regardless of the chosen arm. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}
variable {ord : Option Nat} {value : Option (List UInt8)} {d : Nat}
variable {left right i j : Nat} {rest body : List UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat}

def continuation (len stop : Nat) : Saved := ⟨len, stop, 0, 0, 0⟩

private theorem zeros (a : RAM) (ptr : Nat) :
    let z := storeLE a 4 (ptr+32) 0
    readLE z 1 (ptr+32) = 0 ∧ readLE z 1 (ptr+33) = 0 ∧ readLE z 2 (ptr+34) = 0 := by
  simp only [readLE, storeLE]
  simp

private theorem resident (small : frames.length < 36) (limited : ids.length ≤ 4)
    (fits : len < 2^32) (within : mid ≤ stop) (end_ : stop ≤ len)
    (fields : Frames v a frames) (slots : Ids v a ids)
    (count : readLE a 4 (v 12+464) = ids.length) (cursor : readLE a 8 (v 12+16) = pos) :
    Resident v (deepen v frames.length (save v frames.length len mid stop a))
      ⟨pos, mid, continuation len stop::frames, ids⟩ := by
  unfold deepen
  refine ⟨?_, ?_, read_store _ _ _ _ (show frames.length+1 < 2^32 by omega), ?_,
    ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, fields.keep ?_⟩, slots.keep ?_⟩
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (read_same _ _ fun i lo hi => save.outside i (by omega) (by omega)).trans cursor
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show mid < 2^64 by omega)
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (read_same _ _ fun i lo hi => save.outside i (by omega) (by omega)).trans count
  · unfold save recordSlot
    iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  · unfold save recordSlot
    iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show stop < 2^32 by omega)
  · unfold save recordSlot
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (zeros _ _).1
  · unfold save recordSlot
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (zeros _ _).2.1
  · unfold save recordSlot
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (zeros _ _).2.2
  all_goals
    intro i lo hi
    rw [store_outside _ _ _ _ _ (by omega)]
    exact save.outside i (by omega) (by omega)

theorem branchState.resident (small : frames.length < 36) (limited : ids.length ≤ 4)
    (fits : len < 2^32) (within : mid ≤ stop) (end_ : stop ≤ len)
    (fields : ExecStack v a frames ids) (cursor : readLE a 8 (v 12+16) = pos) :
    Resident v (branchState v frames.length len mid stop yes a)
      ⟨if yes then pos else mid, if yes then mid else stop, continuation len stop::frames, ids⟩ := by
  cases yes
  · refine Conditional.resident small limited fits (Nat.le_refl _) end_
      (fields.frames.keep ?_) (fields.slots.keep ?_) ?_ (read_store _ _ _ _ (show mid < 2^64 by omega))
    · exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
    · exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact fields.count
  exact Conditional.resident small limited fits within end_ fields.frames fields.slots
    fields.count cursor

theorem branchState.keep {k : Nat} (small : n < 36)
    (away : k < v 12+8 ∨ v 12+464 ≤ k) :
    branchState v n len mid stop yes a k = a k := by
  rw [branchState, deepen, store_outside _ _ _ _ _ (by omega)]
  exact branchRAM.keep small (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
