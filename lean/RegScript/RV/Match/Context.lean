import RegScript.RV.Match.Frame

/-! Values carried through a paged match copy, including the adjusted
stack pointer and registers untouched by the calling convention. -/
namespace RegScript.RVPagedMatch
open RV64

structure CopyFrame (caller : Registers) (f out remain : Nat) (s : Registers) : Prop where
  fixed : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ 31 < i → s i = caller i
  sp : s 2 = f
  output : s 18 = out
  flag : s 19 = 1
  threshold : s 23 = 3
  limit : s 24 = 62
  length : s 26 = remain
  size : s 27 = 2048

abbrev carried (i : Nat) :=
  i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 18 ∨ i = 19 ∨ i = 23 ∨
    i = 24 ∨ i = 26 ∨ i = 27 ∨ 31 < i

theorem CopyFrame.keep {caller s t : Registers} {f out remain : Nat}
    (prev : CopyFrame caller f out remain s) (h : ∀ i, carried i → t i = s i) :
    CopyFrame caller f out remain t := by
  refine ⟨?_, (h 2 (by decide)).trans prev.sp, (h 18 (by decide)).trans prev.output,
    (h 19 (by decide)).trans prev.flag, (h 23 (by decide)).trans prev.threshold,
    (h 24 (by decide)).trans prev.limit, (h 26 (by decide)).trans prev.length,
    (h 27 (by decide)).trans prev.size⟩
  intro i fixed
  exact (h i (by unfold carried; omega)).trans (prev.fixed i fixed)

theorem CopyFrame.write {caller s : Registers} {f out remain i x : Nat}
    (prev : CopyFrame caller f out remain s) (ok : ¬carried i) :
    CopyFrame caller f out remain (put s i x) := by
  apply prev.keep
  intro j stable
  rw [put, if_neg (by intro eq; exact ok (eq ▸ stable))]

theorem CopyFrame.subtract {r s t : Registers} {f out len n : Nat}
    (frame : CopyFrame r f out len s)
    (kept : ∀ i, (i < 10 ∨ 17 < i) → i ≠ 26 → t i = s i) (left : t 26 = len-n) :
    CopyFrame r f out (len-n) t := by
  refine ⟨?_, (kept 2 (by decide) (by decide)).trans frame.sp,
    (kept 18 (by decide) (by decide)).trans frame.output,
    (kept 19 (by decide) (by decide)).trans frame.flag,
    (kept 23 (by decide) (by decide)).trans frame.threshold,
    (kept 24 (by decide) (by decide)).trans frame.limit, left,
    (kept 27 (by decide) (by decide)).trans frame.size⟩
  intro i stable
  exact (kept i (by omega) (by omega)).trans (frame.fixed i stable)

end RegScript.RVPagedMatch
