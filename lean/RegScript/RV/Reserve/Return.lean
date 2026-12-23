import RegScript.RV.Reserve.Image
import RegScript.RVSpills
import RegScript.Admission

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def code := loadLinked reserveBytes 0

theorem words : code.length = 200 := by decide +kernel

def Apart (f p n : Nat) : Prop := p+n ≤ f ∨ f+160 ≤ p

def fixed (i : Nat) : Prop := i = 0 ∨ i = 3 ∨ i = 4 ∨ 28 ≤ i

structure Active (r s : Registers) (f : Nat) : Prop where
  sp : s 2 = f
  keep : ∀ i, fixed i → volatile i = false → s i = r i

theorem Active.change {r s : Registers} {f d v : Nat} (a : Active r s f)
    (ok : d ≠ 2 ∧ ¬ fixed d) : Active r (put s d v) f := by
  refine ⟨(if_neg (Ne.symm ok.1)).trans a.sp, ?_⟩
  intro i hi hv
  exact (if_neg (show i ≠ d by rintro rfl; exact ok.2 hi)).trans (a.keep i hi hv)

theorem Active.call {r s t : Registers} {f : Nat} (a : Active r s f)
    (hold : Restores s t) : Active r t f :=
  ⟨(hold 2 (by decide) rfl).trans a.sp, fun i hi hv =>
    (hold i (by unfold fixed at hi; omega) hv).trans (a.keep i hi hv)⟩

structure Stack (r : Registers) (f : Nat) : Prop where
  room : f+160 < 2^64
  stack : r 2 = f+160
  ret : ReturnAddress code.length (r 1)
  fits : ∀ i, r i < 2^64

structure Layout (r : Registers) (f : Nat) : Prop extends Stack r f where
  budget : r 10+4 ≤ 2^64
  ticks : r 13+4 ≤ 2^64
  blockAway : Apart f (r 10) 4
  ticksAway : Apart f (r 13) 4
  separate : r 10+4 ≤ r 13 ∨ r 13+4 ≤ r 10

def Scratch (f : Nat) (m after : RAM) : Prop :=
  ∀ p, p < f+20 ∨ f+56 ≤ p → after p = m p

theorem Scratch.trans {f : Nat} {a b c : RAM} (ab : Scratch f a b)
    (bc : Scratch f b c) : Scratch f a c := fun p h => (bc p h).trans (ab p h)

def Outside (f : Nat) (m after : RAM) : Prop :=
  ∀ p, p < f ∨ f+160 ≤ p → after p = m p

theorem Scratch.outside {f : Nat} {m after : RAM} (sc : Scratch f m after) :
    Outside f m after := fun p h => sc p (by omega)

theorem Outside.read {f addr n : Nat} {m after : RAM} (same : Outside f m after)
    (sep : Apart f addr n) : readLE after n addr = readLE m n addr :=
  read_same _ _ fun p _ _ => same p (by unfold Apart at sep; omega)

def spills : List (Nat × Nat) :=
  [(1,152), (8,144), (9,136), (18,128), (19,120), (20,112), (21,104),
   (22,96), (23,88), (24,80), (25,72), (26,64), (27,56)]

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
    (valid : ∀ x ∈ fields, 56 ≤ x.2 ∧ x.2+8 ≤ 160)
    (old : consistent (Spill.loads r f fields) a)
    (agree : ∀ p, f+56 ≤ p → p < f+160 → b p = a p) :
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
    let t := put t 2 (a.plus (s 2) 160)
    dispatch code.length (jalrTarget (t 1) 0) t
      (execute a code k)) spills s

theorem leave {r s : Registers} {f result : Nat} (k : Nat)
    (layout : Stack r f) (active : Active r s f) (value : s 10 = result) :
    (execute rv code (k+15) 27 s).reaches (Spill.loads r f spills) (Returned r result) := by
  have step (a : Alu) : execute a code (k+15) 27 s = restore a s k := by rfl
  have room := layout.room
  have add : rv.plus f 160 = r 2 := (Nat.mod_eq_of_lt room).trans layout.stack.symm
  rw [step]
  rw [restore, active.sp, add]
  have valid : ∀ x ∈ spills, x.2 < 160 := by decide +kernel
  refine Spill.restore_eq room (fun x hx => ⟨valid x hx, layout.fits _⟩) ?_
  refine return_to_caller (s := put (Spill.reset r spills s) 2 (r 2))
    layout.ret ?_ (by exact value) _
  intro i hi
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

theorem finish {r s : Registers} {f : Nat} {m after : RAM} {answer : Option (Nat × Nat)}
    (k : Nat) (layout : Stack r f) (active : Active r s f)
    (frame : Frame r (output r m answer) f after) (value : s 10 = answer.isSome.toNat) :
    Done r m f answer ((execute rv code (k+15) 27 s).drive after) := by
  obtain ⟨done, mem⟩ := reaches_drive (leave k layout active value) frame.restores
  refine ⟨done, ?_⟩
  rw [mem]
  exact frame.outside

theorem reject {r s : Registers} {f j : Nat} {m after : RAM}
    (layout : Stack r f) (frame : Frame r m f after)
    (active : Active r s f) (fuel : 16 ≤ j) :
    Done r m f none ((execute rv code j 26 s).drive after) := by
  have step (a : Alu) (k : Nat) : execute a code (k+1) 26 s =
      execute a code k 27 (put s 10 (a.plus 0 0)) := by rfl
  rw [show j = j-16+15+1 by omega, step]
  exact finish _ layout (active.change (by unfold fixed; omega)) frame rfl

end RegScript.RVReserve
