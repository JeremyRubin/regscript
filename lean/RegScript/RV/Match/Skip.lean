import RegScript.RV.Match.Advance
import RegScript.RV.Match.Context
import RegScript.RVRam

namespace RegScript.RVPagedMatch
open RV64

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- A disabled visitor jumps directly to the loop latch. An enabled
visitor between boundaries checks the output size before taking the
same path. Only the cursor changes in RAM. -/
theorem drive_skip {r s : Registers} {f out pos n len dist size visitor fuel : Nat} {m : RAM}
    (record : out+184 ≤ 2^64) (within : pos+len ≤ size) (cap : size ≤ 4000000)
    (ge : 103 ≤ fuel) (frame : CopyFrame r f out len s) (piece : s 8 = n)
    (offset : s 9 = dist) (fits : n ≤ len) (cursor : readLE m 4 (out+8) = pos)
    (ptr : readLE m 8 (out+160) = visitor)
    (stored : visitor ≠ 0 → readLE m 4 (out+12) = size)
    (skip : ¬Visit visitor (pos+n) size) :
    ∃ j t, 91 ≤ j ∧ CopyFrame r f out (len-n) t ∧ t 9 = dist ∧
      (execute rv code fuel 194 s).drive m =
        (execute rv code j (if len = n then 207 else 40) t).drive
          (storeLE m 4 (out+8) (pos+n)) := by
  let next := storeLE m 4 (out+8) (pos+n)
  have resume (j : Nat) (t : Registers) (left : 93 ≤ j) (keep : Unchanged s t 10 17) :
      ∃ k u, 91 ≤ k ∧ CopyFrame r f out (len-n) u ∧ u 9 = dist ∧
        (execute rv code j 38 t).drive next =
          (execute rv code k (if len = n then 207 else 40) u).drive next := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    rw [advance_resume ((keep 8 (by decide)).trans piece)
      ((keep 26 (by decide)).trans frame.length) fits (by omega)]
    refine ⟨k, put t 26 (len-n), by omega, frame.subtract ?_ rfl,
      (keep 9 (by decide)).trans offset, rfl⟩
    intro i away other
    rw [put, if_neg other, keep i away]
  obtain ⟨old, inc, low, bits, count, keep⟩ :=
    advance_values s visitor (show pos+n ≤ size by omega) cap
  have addr (i : Nat) (small : i ≤ 160) : rv.plus out i = out+i := add_fits (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k+10 := ⟨fuel-10, by omega⟩
  rw [advance_step, frame.output, piece, addr 8 (by decide), addr 160 (by decide),
    addr 12 (by decide), Trace.drive, cursor, Trace.drive, ptr, old]
  dsimp only
  rw [inc, low, Trace.drive]
  by_cases disabled : visitor = 0
  · rw [if_pos disabled]
    exact resume (k+5) _ (by omega) keep
  have edge : (pos+n)%2048 ≠ 0 := fun h => skip ⟨disabled, .inl h⟩
  have more : pos+n ≠ size := fun h => skip ⟨disabled, .inr h⟩
  have load : readLE next 4 (out+12) = size :=
    (read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)).trans (stored disabled)
  rw [if_neg disabled, bits, if_neg edge, Trace.drive, load, count, if_neg more]
  exact resume k _ (by omega) ((keep.write (d := 12) (by decide)).write (d := 12) (by decide))

end RegScript.RVPagedMatch
