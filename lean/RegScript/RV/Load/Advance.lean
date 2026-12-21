import RegScript.RV.Load.End

namespace RegScript.RVReadLiterals
open RV64 Zstd RestrictedC

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

def Complete (r : Registers) (m : RAM) (src : Nat) (run : Trace × RAM) : Option Four → Prop
  | none => Returned r 0 run.1
  | some v => Returned r 1 run.1 ∧ run.2 = v.memory m (r 13) src

/-- A failed jump restores the caller immediately. On success the
remaining parser starts at the next PC with the updated memory. -/
theorem Jump.advance (i : Jump) {r s : Registers} {initial m before : RAM} {rest : ByteArray × Nat → Option Four}
    {f src count off j : Nat} {input : ByteArray} {run : Trace × RAM}
    (area : FourArea r f src input) (live : Live r initial f src input s m)
    (total : s 10 = count) (segment : s 11 = zstdLiteralProgram.segment count)
    (record : i.record s = r 13) (base : s 14 = src)
    (size : i.available rv s = input.size-off) (ptr : i.pointer rv s = src+off)
    (range : 6 ≤ off ∧ off ≤ input.size)
    (time : 46+i.cost ≤ j) (step : run = (execute rv code j i.entry s).drive m)
    (resume : ∀ (a : ByteArray × Nat) k t,
      let after := i.writes m (r 13) (src+off) a.2
      off+a.1.size ≤ input.size → j ≤ k+31+i.cost →
      run = (execute rv code k i.nextPC t).drive after →
      Live r initial f src input t after → t 10 = count →
      t 11 = zstdLiteralProgram.segment count →
      i.Next t (r 13) src (src+off) a.1.size (input.size-off) →
      Complete r before src run (rest a)) :
    Complete r before src run ((i.readPart input off).bind rest) := by
  have actual := i.drive_part (j-31-i.cost) input record base size ptr area.room range
    area.fits area.small area.source live.data
  dsimp only at actual
  rw [show j-31-i.cost+31+i.cost = j by omega, ← step] at actual
  cases h : i.readPart input off with
  | none =>
    rw [h] at actual
    exact live.reject area (by omega : 15 ≤ j-31-i.cost) actual
  | some a =>
    rw [h] at actual
    obtain ⟨k, t, time, eq, same, length, width, next⟩ := actual
    exact resume a k t (Jump.part_span h).2.1 (by omega) eq (live.advance area same (i.outside _ _ _ _))
      (length.trans total) (width.trans segment) next

end RegScript.RVReadLiterals
