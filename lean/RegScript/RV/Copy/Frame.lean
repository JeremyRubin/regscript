import RegScript.RV.Copy.Image
import RegScript.RVSpills

namespace RegScript.RVCopyLiterals
open RV64

set_option maxRecDepth 8192

def spills : List (Nat × Nat) :=
  [(1,56), (8,48), (9,40), (18,32), (19,24), (20,16), (21,8)]

def saves (s : Registers) (f : Nat) := Spill.saves s f spills
def loads (s : Registers) (f : Nat) := Spill.loads s f spills

private theorem within : ∀ x ∈ spills, x.2+8 ≤ 64 := by decide +kernel

theorem saves_outside (r : Registers) (f : Nat) (mem : RAM) (p : Nat)
    (away : p < f ∨ f+64 ≤ p) :
    applyStores (saves r f) mem p = mem p := by
  apply Spill.untouched_byte (fields := spills)
  intro x hx
  have := within x hx
  omega

structure Stack (r : Registers) (f : Nat) : Prop where
  addr : ReturnAddress code.length (r 1)
  room : f+64 < 2^64
  sp : f+64 = r 2
  fits : ∀ i, r i < 2^64

/-- The other preserved registers are restored from the frame. -/
abbrev fixed (i : Nat) := i = 0 ∨ i = 3 ∨ i = 4 ∨ 22 ≤ i ∧ i ≤ 27 ∨ 31 < i

structure Frame (r : Registers) (f : Nat) (s : Registers) : Prop where
  sp : s 2 = f
  same : ∀ i, fixed i → s i = r i

theorem Frame.enter (r : Registers) (f : Nat) : Frame r f (put r 2 f) := by
  refine ⟨rfl, ?_⟩
  intro i hi
  rw [put, if_neg (by unfold fixed at hi; omega)]

theorem Frame.write {r s : Registers} {f i v : Nat} (frame : Frame r f s)
    (scratch : i ≠ 2 ∧ ¬fixed i) : Frame r f (put s i v) := by
  refine ⟨?_, ?_⟩
  · rw [put, if_neg (Ne.symm scratch.1), frame.sp]
  · intro j keep
    rw [put, if_neg (fun h : j = i => scratch.2 (h ▸ keep)), frame.same _ keep]

theorem Frame.host {r s t : Registers} {f : Nat} (frame : Frame r f s)
    (safe : Restores s t) : Frame r f t := by
  refine ⟨(safe 2 (by decide) rfl).trans frame.sp, ?_⟩
  intro i hi
  exact (safe i (by unfold fixed at hi; omega) (by simp [volatile]; unfold fixed at hi; omega)).trans
    (frame.same _ hi)

private theorem prologue (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+8) 0 s =
      let f := m.plus (s 2) (2^64-64)
      Spill.save m s f (execute m code k 8 (put s 2 f)) spills := by rfl

private theorem epilogue (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+9) 154 s =
      Spill.restore m (s 2) (fun r =>
        let t := put r 2 (m.plus (s 2) 64)
        dispatch code.length (jalrTarget (r 1) 0) t (execute m code k))
        spills s := by rfl

private theorem alloc {r : Registers} {f : Nat} (stack : Stack r f) :
    rv.plus (r 2) (2^64-64) = f := by
  change (r 2 + (2^64-64)) % 2^64 = f
  rw [← stack.sp]
  have := stack.room
  omega

theorem enter_trace {r : Registers} {f k : Nat} {rest : List Event} {finish : Trace → Prop}
    (stack : Stack r f) (body : (execute rv code k 8 (put r 2 f)).reaches rest finish) :
    (linked copyLiteralsBytes (k+8) r).reaches (saves r f ++ rest) finish := by
  change (execute rv code (k+8) 0 r).reaches _ _
  rw [prologue]
  dsimp only
  rw [alloc stack]
  refine Spill.save_eq (fields := spills) stack.room ?_ body
  intro x hx
  have := within x hx
  omega

theorem enter {r : Registers} {f : Nat} (stack : Stack r f)
    (k : Nat) (m : RAM) :
    (linked copyLiteralsBytes (k+8) r).drive m =
      (execute rv code k 8 (put r 2 f)).drive (applyStores (saves r f) m) := by
  change (execute rv code (k+8) 0 r).drive m = _
  rw [prologue]
  dsimp only
  rw [alloc stack]
  have plus (x : Nat) (hx : x ≤ 56) : rv.plus f x = f+x :=
    Nat.mod_eq_of_lt (by have := stack.room; omega : f+x < 2^64)
  simp (disch := decide) only [Spill.save, spills, Trace.drive, saves,
    Spill.saves, List.map_cons, List.map_nil, applyStores, plus]

theorem leave {s r : Registers} {k f value : Nat} (stack : Stack r f)
    (frame : Frame r f s) (result : s 10 = value) :
    (execute rv code (k+9) 154 s).reaches (loads r f) (Returned r value) := by
  rw [epilogue, frame.sp, show rv.plus f 64 = r 2 from
    (Nat.mod_eq_of_lt stack.room).trans stack.sp]
  refine Spill.restore_eq (fields := spills) stack.room (fun x hx => ⟨?_, stack.fits _⟩) ?_
  · have := within x hx
    omega
  refine return_to_caller (s := put (Spill.reset r spills s) 2 (r 2)) stack.addr ?_ (by exact result) _
  intro i hi
  by_cases sp : i = 2
  · simp [put, sp]
  rw [put, if_neg sp]
  apply Spill.reset_eq
  by_cases keep : fixed i
  · exact .inl (frame.same i keep)
  · right
    simp [volatile] at hi
    simp [spills]
    unfold fixed at keep
    omega

def Saved (r : Registers) (f : Nat) (m after : RAM) :=
  ∀ p, f ≤ p → p < f+64 → after p = applyStores (saves r f) m p

theorem drive_leave {s r : Registers} {k f value : Nat} {m after : RAM} (stack : Stack r f)
    (frame : Frame r f s) (result : s 10 = value) (saved : Saved r f m after) :
    let run := (execute rv code (k+9) 154 s).drive after
    Returned r value run.1 ∧ run.2 = after := by
  have ok : consistent (loads r f) after :=
    Spill.restore_fields stack.fits within (by decide +kernel) saved
  exact reaches_drive (leave stack frame result) ok

end RegScript.RVCopyLiterals
