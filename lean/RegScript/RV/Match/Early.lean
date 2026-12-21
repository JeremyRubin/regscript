import RegScript.RV.Match.Frame

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame

set_option maxRecDepth 8192

private theorem past_window (s : Registers) (f k : Nat)
    (addr : ReturnAddress code.length (s 1)) (space : f+112 < 2^64)
    (stack : f+112 = s 2) (fits : ∀ i, s i < 2^64) (far : 16384 < s 11) :
    (execute rv code (k+16+6) 14 (put s 2 f)).reaches (loads s f) (Returned s 0) := by
  have nonzero : put s 2 f 11 ≠ 0 := by change s 11 ≠ 0; omega
  have outside : 16384 < put s 2 f 11 := far
  rw [prepare rv _ (k+16), if_neg nonzero, if_pos outside]
  refine leave (k := k) (value := 0) addr space stack fits ?_ rfl
  unfold preparedRegs
  repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)

/-- A distance outside the 16 KiB window fails before any output load,
even when the caller requested a zero-length match. -/
theorem call_distance_past_window (regs : Registers) (f k : Nat)
    (addr : ReturnAddress code.length (regs 1)) (space : f+112 < 2^64)
    (stack : f+112 = regs 2) (fits : ∀ i, regs i < 2^64) (far : 16384 < regs 11) :
    (linked emitPagedMatchBytes (k+16+6+14) regs).reaches
      (saves regs f ++ loads regs f) (Returned regs 0) :=
  enter_frame (s := regs) (k := k+16+6) (f := f) (rest := loads regs f)
    (finish := Returned regs 0) space stack (past_window regs f k addr space stack fits far)

private theorem success (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+1) 206 s = execute m code k 207 (put s 19 (m.plus 0 1)) := by rfl

private theorem empty (s : Registers) {out pos dist k : Nat} {rest : List Event}
    {finish : Trace → Prop} (record : out+160 ≤ 2^64) (small : pos < 2^31)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (arg : s 10 = out) (offset : s 11 = dist) (length : s 12 = 0)
    (next : ∀ t, Unchanged s t 8 27 → t 19 = 1 →
      (execute rv code (k+4) 207 t).reaches rest finish) :
    (execute rv code (k+9+6) 14 s).reaches (.read 4 (out+8) pos :: rest) finish := by
  have outEq : preparedRegs rv s 18 = out := by
    change rv.plus (s 10) 0 = _
    rw [arg]
    exact add_fits (by omega)
  have distEq : preparedRegs rv s 9 = dist := by
    change rv.plus (s 11) 0 = _
    rw [offset]
    exact add_fits (by omega)
  have num : rv.signed 32 pos = pos := if_pos small
  have len : preparedRegs rv s 12 = 0 := length
  rw [prepare rv s (k+9), offset, if_neg positive, if_neg (Nat.not_lt.mpr window),
    beginLoop rv _ k, outEq]
  refine ⟨rfl, add_fits (by omega), by omega, ?_⟩
  dsimp only
  rw [num, distEq, if_neg (Nat.not_lt.mpr valid), if_pos len, success rv _ (k+4)]
  refine next _ ?_ rfl
  unfold preparedRegs
  repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)

/-- Once distance has passed both checks, zero length succeeds. The
position is read exactly once and the page table is untouched. -/
theorem call_empty_match (regs : Registers) (k : Nat) {out pos dist f : Nat}
    (record : out+160 ≤ 2^64) (small : pos < 2^31)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (addr : ReturnAddress code.length (regs 1)) (space : f+112 < 2^64)
    (stack : f+112 = regs 2) (fits : ∀ i, regs i < 2^64)
    (arg : regs 10 = out) (offset : regs 11 = dist) (length : regs 12 = 0) :
    (linked emitPagedMatchBytes (k+12+9+6+14) regs).reaches
      (saves regs f ++ .read 4 (out+8) pos :: loads regs f) (Returned regs 1) :=
  enter_frame (s := regs) (k := k+12+9+6) (f := f)
    (rest := .read 4 (out+8) pos :: loads regs f)
    (finish := Returned regs 1) space stack
    (empty (put regs 2 f) (k := k+12) (rest := loads regs f) (finish := Returned regs 1)
      record small positive window valid arg offset length fun t keep value =>
        leave (s := t) (k := k) addr space stack fits keep value)

end RegScript.RVPagedMatch
