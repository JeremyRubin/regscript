import RegScript.FourHNativeLayout
import RegScript.FourHFlatRead
import RegScript.FourHQuickTable
import RegScript.FourHHistogram

namespace RegScript.FourHNative
open FourHWire FourHCanonical
open FourHQuickPrefix (start)

def sizesAt (count : Nat → Nat) (w n : Nat) :=
  (List.range' w n).map count

private theorem sizesAt_cons (count : Nat → Nat) (w n : Nat) :
    sizesAt count w (n+1) = count w :: sizesAt count (w+1) n := by simp [sizesAt, List.range'_succ]

theorem firstCodes_at (count : Nat → Nat) (w n i : Nat) (bound : i < n) :
    (firstCodes (start count w) (symbolOffset count w) (sizesAt count w n))[i]? =
      some (start count (w+i), symbolOffset count (w+i)) := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    rw [sizesAt_cons, firstCodes]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem?_cons_succ]
      rw [Nat.mul_comm _ 2, ← start, ← symbolOffset, ih (w+1) i (by omega)]
      rw [show w+1+i = w+(i+1) by omega]

theorem fit_row (count : Nat → Nat) (w n i : Nat) (inRange : i < n)
    (fit : fits (start count w) (2^w) (sizesAt count w n)) :
    start count (w+i) + count (w+i) ≤ 2^(w+i) := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    rw [sizesAt_cons, fits] at fit
    cases i with
    | zero => simpa using fit.1
    | succ i =>
      have h := ih (w+1) i (by omega) (by simpa [start, Nat.pow_succ, Nat.mul_comm] using fit.2)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h

/-- Adding unoccupied widths below a code tree scales both its occupancy
and available room by the same power of two. -/
private theorem fit_empty (k first room : Nat) :
    fits first room (List.replicate k 0) ↔ first = room := by
  induction k generalizing first room with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, fits, ih]
    omega

private theorem pad_right (ns : List Nat) (k first room : Nat) :
    fits first room (ns ++ List.replicate k 0) ↔ fits first room ns := by
  induction ns generalizing first room with
  | nil => simp [fits, fit_empty]
  | cons n ns ih => simp [fits, ih]

private theorem beyond (rows : Code) (w n : Nat) (past : rows.size ≤ w) :
    sizesAt (rowCounts rows) w n = List.replicate n 0 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [sizesAt_cons, List.replicate_succ, ih (w+1) (by omega)]
    simp [rowCounts, show ¬w < rows.size by omega]

theorem layout_fits_wire (rows : Code) (n : Nat) (size : rows.size = n+1) (bound : n ≤ 15) :
    fits 0 2 (sizesAt (rowCounts rows) 1 15) ↔ kraftSlots rows n = 2^n := by
  have join : sizesAt (rowCounts rows) 1 15 =
      sizesAt (rowCounts rows) 1 n ++ sizesAt (rowCounts rows) (1+n) (15-n) := by
    simp [sizesAt, ← List.map_append, show n+(15-n)=15 by omega]
  rw [join, beyond rows (1+n) (15-n) (by omega), pad_right, ← native_complete_iff]
  apply iff_of_eq
  congr 1
  unfold sizesAt counts
  apply List.map_congr_left
  intro w hw
  have within : w < rows.size := by have := List.mem_range'.mp hw; obtain ⟨i,hi,eq⟩ := this; simp at eq; omega
  simp [rowCounts, within]

end RegScript.FourHNative
