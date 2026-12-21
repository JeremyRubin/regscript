import RegScript.RV.Reserve.Add

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def spills : List (Nat × Nat) :=
  [(1,120), (8,112), (9,104), (18,96), (19,88), (20,80), (21,72), (22,64),
   (23,56), (24,48), (25,40)]

def output (r : Registers) (m : RAM) : Option (Nat × Nat) → RAM
  | none => m
  | some (remaining, ticks) => storeLE (storeLE m 4 (r 10) remaining) 4 (r 13) ticks

def Done (r : Registers) (m : RAM) (f : Nat) (answer : Option (Nat × Nat)) (run : Trace × RAM) :=
  Returned r answer.isSome.toNat run.1 ∧ Outside f (output r m answer) run.2

/-- Only the saved registers have to survive inside the frame. -/
structure Frame (r : Registers) (m : RAM) (f : Nat) (after : RAM) : Prop where
  outside : Outside f m after
  restores : consistent (Spill.loads r f spills) after

private theorem saved {r : Registers} {f : Nat} {a b : RAM} {fields : List (Nat × Nat)}
    (valid : ∀ x ∈ fields, 40 ≤ x.2 ∧ x.2+8 ≤ 128)
    (old : consistent (Spill.loads r f fields) a)
    (agree : ∀ p, f+40 ≤ p → p < f+128 → b p = a p) :
    consistent (Spill.loads r f fields) b := by
  induction fields with
  | nil => trivial
  | cons x xs ih =>
    rw [List.forall_mem_cons] at valid
    obtain ⟨lo, hi⟩ := valid.1
    exact ⟨(read_same _ _ fun _ _ _ => agree _ (by omega) (by omega)).trans old.1,
      ih valid.2 old.2⟩

theorem Frame.scratch {r : Registers} {f : Nat} {m a b : RAM}
    (frame : Frame r m f a) (sc : Scratch f a b) : Frame r m f b :=
  ⟨fun p h => (sc.outside p h).trans (frame.outside p h),
    saved (by decide +kernel) frame.restores (fun p lo _ => sc p (.inr lo))⟩

theorem Frame.store {r : Registers} {f p v : Nat} {m a : RAM}
    (frame : Frame r m f a) (sep : Apart f p 4) :
    Frame r (storeLE m 4 p v) f (storeLE a 4 p v) := by
  constructor
  · intro i hi
    have same := frame.outside i hi
    simp only [storeLE, same]
  · refine saved (by decide +kernel) frame.restores ?_
    exact fun _ _ _ => store_outside _ _ _ _ _ (by unfold Apart at sep; omega)

private def restore (a : Alu) (s : Registers) (k : Nat) :=
  Spill.restore a (s 2) (fun t =>
    let t := put t 2 (a.plus (s 2) 128)
    dispatch code.length (jalrTarget (t 1) 0) (put t 10 (a.plus (s 14) 0))
      (execute a code k)) spills s

theorem finish {r s : Registers} {f : Nat} {m after : RAM} {answer : Option (Nat × Nat)}
    (k : Nat) (layout : Layout r f) (active : Active r s f)
    (frame : Frame r (output r m answer) f after) (value : s 14 = answer.isSome.toNat) :
    Done r m f answer ((execute rv code (k+14) 102 s).drive after) := by
  have step (a : Alu) : execute a code (k+14) 102 s = restore a s k := by rfl
  have room := layout.room
  have add : rv.plus f 128 = r 2 := (Nat.mod_eq_of_lt room).trans layout.stack.symm
  have ret : rv.plus (s 14) 0 = answer.isSome.toNat := by rw [value]; cases answer <;> rfl
  have trace : (restore rv s k).reaches (Spill.loads r f spills) (Returned r answer.isSome.toNat) := by
    rw [restore, active.sp, add, ret]
    have valid : ∀ x ∈ spills, x.2 < 128 := by decide +kernel
    refine Spill.restore_eq room (fun x hx => ⟨valid x hx, layout.fits _⟩) ?_
    refine return_to_caller (s := put (put (Spill.reset r spills s) 2 (r 2)) 10 answer.isSome.toNat)
      layout.ret ?_ rfl _
    intro i hi
    rw [put, if_neg (show i ≠ 10 by rintro rfl; contradiction)]
    by_cases sp : i = 2
    · simp [put, sp]
    rw [put, if_neg sp]
    apply Spill.reset_eq
    by_cases other : fixed i
    · exact .inl (active.keep i other hi)
    right
    simp [volatile] at hi
    simp [spills]
    unfold fixed at other
    omega
  obtain ⟨done, mem⟩ := reaches_drive trace frame.restores
  rw [step]
  refine ⟨done, ?_⟩
  rw [mem]
  exact frame.outside

theorem reject {r s : Registers} {f j : Nat} {m after : RAM}
    (layout : Layout r f) (frame : Frame r m f after)
    (active : Active r s f) (fuel : 15 ≤ j) :
    Done r m f none ((execute rv code j 101 s).drive after) := by
  have step (a : Alu) (k : Nat) : execute a code (k+1) 101 s =
      execute a code k 102 (put s 14 (a.plus 0 0)) := by rfl
  rw [show j = j-15+14+1 by omega, step]
  exact finish _ layout (active.change (by unfold fixed; omega)) frame rfl

end RegScript.RVReserve
