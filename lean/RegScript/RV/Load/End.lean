import RegScript.RV.Load.FourMemory

namespace RegScript.RVReadLiterals
open RV64 Zstd RestrictedC
open RVCopyLiterals (PlainAt)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private theorem end_valid (input : ByteArray) (count off : Nat) :
    let tail := input.extract off input.size
    match readEnd input count off with
    | none => ¬fourthValid count tail
    | some d => fourthValid count tail ∧ d.1 = tail := by
  intro tail
  unfold readEnd fourthValid
  dsimp only
  cases startBits (input.extract off input.size) with
  | none => simp
  | some bits =>
    by_cases valid : 3*zstdLiteralProgram.segment count < count ∨ bits = 0
    · simp [guard, valid, tail]
    · simp [guard, valid, failure]

theorem drive_end {r s : Registers} {initial m : RAM} {f src count off n j : Nat}
    {input : ByteArray} {run : Trace × RAM}
    (area : FourArea r f src input) (live : Live r initial f src input s m)
    (full : off+n ≤ input.size) (small : count < 2^31) (enough : 6 ≤ count)
    (total : s 10 = count) (segment : s 11 = zstdLiteralProgram.segment count)
    (next : Jump.third.Next s (r 13) src (src+off) n (input.size-off))
    (time : 62 ≤ j) (step : run = (execute rv code j 726 s).drive m) :
    match readEnd input count (off+n) with
    | none => Returned r 0 run.1
    | some d => Returned r 1 run.1 ∧ run.2 = fourthMemory m (r 13) (src+off+n) d.1 := by
  obtain ⟨record, base, third, left⟩ := next
  let tail := input.extract (off+n) input.size
  have len : tail.size = input.size-(off+n) := by simp [tail, ByteArray.size_extract]
  have data : PlainAt m (src+off+n) tail 0 tail.size := by
    rw [len, Nat.add_assoc]
    refine suffix (m := m) (src := src) ?_ full
    intro i hi
    simpa only [Nat.zero_add] using live.data.2 i hi
  have fits := area.fits
  have limit := area.small
  have separate := area.source
  obtain ⟨k, t, fuel, eq, success, result, sp, same⟩ :=
    drive_fourth (s := s) (n := n) (j-48) tail total segment record (by omega)
      third base small enough area.room (by omega) (by omega) (by omega) data
  rw [show j-48+48 = j by omega, ← step] at eq
  have done := live.advance area
    (show Jump.Kept s t from fun i hi => hi.elim (fun h => h.symm ▸ sp) (same i))
    (fourth_outside m (r 13) (src+off+n) tail)
  have restored := drive_return (k-14) area.frame area.sp done.sp area.ret area.registers
    done.fixedRegs done.saved
  dsimp only at restored
  rw [show k-14+14 = k by omega, ← eq] at restored
  have valid := end_valid input count (off+n)
  dsimp only at valid
  cases parsed : readEnd input count (off+n) with
  | none =>
    rw [parsed] at valid
    have zero : t 10 = 0 := result.resolve_right (fun h => valid (success.mp h))
    rw [zero] at restored
    exact restored.1
  | some d =>
    rw [parsed] at valid
    rw [success.mpr valid.1] at restored
    dsimp only
    rw [valid.2]
    exact restored

end RegScript.RVReadLiterals
