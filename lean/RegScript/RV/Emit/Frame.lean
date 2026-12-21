import RegScript.RV.Emit.Image
import RegScript.RVFullFrame

namespace RegScript.RVEmitLiterals
open RV64 RV64.FullFrame

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

structure Stack (r : Registers) (f : Nat) : Prop where
  addr : ReturnAddress code.length (r 1)
  room : f+112 < 2^64
  sp : f+112 = r 2
  fits : ∀ i, r i < 2^64

/-- The other preserved registers are restored from the frame. -/
abbrev fixed (i : Nat) := i = 0 ∨ i = 3 ∨ i = 4 ∨ 31 < i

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
    execute m code (k+14) 0 s =
      let f := m.plus (s 2) (2^64-112)
      Spill.save m s f (execute m code k 14 (put s 2 f)) spills := by rfl

private theorem epilogue (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+16) 360 s =
      Spill.restore m (s 2) (fun r =>
        let t := put r 2 (m.plus (s 2) 112)
        dispatch code.length (jalrTarget (r 1) 0) t (execute m code k))
        spills (put s 10 (m.plus (s 20) 0)) := by rfl

private theorem alloc {r : Registers} {f : Nat} (stack : Stack r f) :
    rv.plus (r 2) (2^64-112) = f := by
  change (r 2 + (2^64-112)) % 2^64 = f
  rw [← stack.sp]
  have := stack.room
  omega

theorem enter_trace {r : Registers} {f k : Nat} {rest : List Event} {finish : Trace → Prop}
    (stack : Stack r f) (body : (execute rv code k 14 (put r 2 f)).reaches rest finish) :
    (linked emitLiteralsBytes (k+14) r).reaches (saves r f ++ rest) finish := by
  change (execute rv code (k+14) 0 r).reaches _ _
  rw [prologue]
  dsimp only
  rw [alloc stack]
  refine Spill.save_eq (fields := spills) stack.room ?_ body
  intro x hx
  have := within x hx
  omega

theorem enter {r : Registers} {f : Nat} (stack : Stack r f)
    (k : Nat) (m : RAM) :
    (linked emitLiteralsBytes (k+14) r).drive m =
      (execute rv code k 14 (put r 2 f)).drive (applyStores (saves r f) m) := by
  change (execute rv code (k+14) 0 r).drive m = _
  rw [prologue]
  dsimp only
  rw [alloc stack]
  have plus (x : Nat) (hx : x ≤ 104) : rv.plus f x = f+x :=
    Nat.mod_eq_of_lt (by have := stack.room; omega : f+x < 2^64)
  simp (disch := decide) only [Spill.save, spills, Trace.drive, saves,
    Spill.saves, List.map_cons, List.map_nil, applyStores, plus]

theorem leave {s r : Registers} {k f value : Nat} (stack : Stack r f)
    (frame : Frame r f s) (result : s 20 = value) (small : value < 2^64) :
    (execute rv code (k+16) 360 s).reaches (loads r f) (Returned r value) := by
  rw [epilogue, frame.sp, result, show rv.plus f 112 = r 2 from
    (Nat.mod_eq_of_lt stack.room).trans stack.sp]
  refine Spill.restore_eq (fields := spills) stack.room (fun x hx => ⟨?_, stack.fits _⟩) ?_
  · have := within x hx
    omega
  apply return_to_caller stack.addr (intact frame.same)
  exact Nat.mod_eq_of_lt small

def Saved (r : Registers) (f : Nat) (m after : RAM) :=
  ∀ p, f ≤ p → p < f+112 → after p = applyStores (saves r f) m p

theorem drive_leave {s r : Registers} {k f value : Nat} {m after : RAM} (stack : Stack r f)
    (frame : Frame r f s) (result : s 20 = value) (small : value < 2^64)
    (saved : Saved r f m after) :
    let run := (execute rv code (k+16) 360 s).drive after
    Returned r value run.1 ∧ run.2 = after :=
  reaches_drive (leave stack frame result small) (loads_consistent stack.fits saved)

theorem begin_emit (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 14 s =
      let t := put s 20 (m.plus 0 1)
      if s 13 = 0 then execute m code k 360 t else execute m code k 16 t := by rfl

/-- A zero request returns success without reading any of the three
pointer arguments. Only the save area is touched. -/
theorem call_empty {r : Registers} {f : Nat} (k : Nat)
    (stack : Stack r f) (zero : r 13 = 0) :
    (linked emitLiteralsBytes (k+16+2+14) r).reaches
      (saves r f ++ loads r f) (Returned r 1) := by
  refine enter_trace (k := k+16+2) (rest := loads r f) stack ?_
  rw [begin_emit rv _ (k+16)]
  dsimp only
  rw [if_pos (show put r 2 f 13 = 0 from zero)]
  exact leave (k := k) (s := put (put r 2 f) 20 (rv.plus 0 1))
    stack ((Frame.enter r f).write (by decide)) rfl (by decide)

theorem drive_empty {r : Registers} {f : Nat} (m : RAM) (k : Nat)
    (stack : Stack r f) (zero : r 13 = 0) :
    let run := (linked emitLiteralsBytes (k+32) r).drive m
    Returned r 1 run.1 ∧ run.2 = applyStores (saves r f) m := by
  have faithful := (consistent_append (saves r f) (loads r f) m).mpr
    ⟨saves_consistent r f m, loads_consistent stack.fits fun _ _ _ => rfl⟩
  have proof := reaches_drive (call_empty k stack zero) faithful
  rw [stores_append, applyStores_loads] at proof
  exact proof

end RegScript.RVEmitLiterals
