import RegScript.RV.Copy.Dispatch

namespace RegScript.RVCopyLiterals
open RV64

set_option maxRecDepth 8192

/-- Only callee-saved values are live across the memory calls. -/
structure Cursor (r : Registers) (f lit n : Nat) (s : Registers) : Prop where
  frame : Frame r f s
  count : s 8 = n
  ptr : s 9 = lit

theorem Cursor.host {r s t : Registers} {f lit n : Nat} (cursor : Cursor r f lit n s)
    (safe : Restores s t) : Cursor r f lit n t :=
  ⟨cursor.frame.host safe, (safe 8 (by decide) rfl).trans cursor.count,
    (safe 9 (by decide) rfl).trans cursor.ptr⟩

structure Bounds (lit f n left : Nat) : Prop where
  valid : lit+16 ≤ 2^64
  separate : lit+16 ≤ f ∨ f+64 ≤ lit
  enough : n ≤ left
  small : left < 2^31

private theorem debit (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 46 s =
      .read 4 (m.plus (s 9) 12) fun left =>
        let next := m.subWord (m.signed 32 left) (s 8)
        .write 4 (m.plus (s 9) 12) (m.low next)
          (execute m code k 154
            (put (put (put s 10 (m.signed 32 left)) 10 next) 10 (m.plus 0 1))) := by rfl

theorem finish_count {r s : Registers} {f lit n left : Nat} {m after : RAM}
    (stack : Stack r f) (cursor : Cursor r f lit n s) (bounds : Bounds lit f n left)
    (saved : Saved r f m after) (count : readLE after 4 (lit+12) = left) :
    let run := (execute rv code 14 46 s).drive after
    Returned r 1 run.1 ∧ run.2 = storeLE after 4 (lit+12) (left-n) := by
  have addr := bounds.valid
  have small := bounds.small
  have enough := bounds.enough
  have sub : rv.low (rv.subWord (rv.signed 32 left) n) = left-n := by
    change subw (sx 32 left) n % 2^32 = _
    rw [sx, if_pos (by omega), subw, sx, if_pos (by omega)]
    omega
  dsimp only
  rw [debit rv _ 9, cursor.ptr, plus_fits (by omega), Trace.drive, count]
  dsimp only
  rw [cursor.count, sub, Trace.drive]
  refine drive_leave (k := 0) (m := m) stack ?_ rfl ?_
  · exact ((cursor.frame.write (by decide)).write (by decide)).write (by decide)
  intro p lo hi
  have := bounds.separate
  rw [store_outside _ _ _ _ _ (by omega), saved p lo hi]

private theorem advance (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 43 s =
      .read 8 (m.plus (s 9) 0) fun src =>
        let next := m.plus src (s 18)
        .write 8 (m.plus (s 9) 0) next
          (execute m code k 46 (put (put s 10 src) 10 next)) := by rfl

theorem finish_raw {r s : Registers} {f lit n left src : Nat} {m after : RAM}
    (stack : Stack r f) (cursor : Cursor r f lit n s) (bounds : Bounds lit f n left)
    (saved : Saved r f m after) (count : readLE after 4 (lit+12) = left)
    (ptr : readLE after 8 lit = src) (step : s 18 = n) (fits : src+n < 2^64) :
    let run := (execute rv code 17 43 s).drive after
    Returned r 1 run.1 ∧ run.2 = storeLE (storeLE after 8 lit (src+n)) 4 (lit+12) (left-n) := by
  have addr := bounds.valid
  dsimp only
  rw [advance rv _ 14, cursor.ptr, move (by omega), Trace.drive, ptr]
  dsimp only
  rw [step, plus_fits fits, Trace.drive]
  refine finish_count (m := m) stack ⟨?_, cursor.count, cursor.ptr⟩ bounds ?_ ?_
  · exact (cursor.frame.write (by decide)).write (by decide)
  · intro p lo hi
    have := bounds.separate
    rw [store_outside _ _ _ _ _ (by omega), saved p lo hi]
  · refine Eq.trans (read_same _ _ ?_) count
    intro p lo hi
    exact store_outside _ _ _ _ _ (by omega)

end RegScript.RVCopyLiterals
