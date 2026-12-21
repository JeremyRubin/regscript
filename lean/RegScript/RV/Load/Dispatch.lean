import RegScript.RV.Load.Coded

namespace RegScript.RVReadLiterals
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

private def advanced (a : Alu) (s : Registers) (next left : Nat) :=
  put (put (put s 12 next) 16 left) 17 (a.plus 0 2)

private theorem take_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+6) 78 s =
      let next := a.plus (s 14) (s 20)
      let left := a.minus (s 17) (s 20)
      let t := advanced a s next left
      .write 8 (a.plus (s 11) 0) next <|
      .write 8 (a.plus (s 11) 8) left <|
      if s 15 ≠ a.plus 0 2 then execute a code k 154 t else execute a code k 84 t := by rfl

def payloadMemory (r : Registers) (m : RAM) (f src left kind bytes count size : Nat) :=
  consume (countedMemory r m f src left kind bytes count) (r 11) (src+bytes) (left-bytes) size

/-- The compressed extent is taken before the decoder chooses between
reading a new tree at word 84 and looking up the prior tree at word 154.
Failure of either size check leaves only the header consumed. -/
theorem drive_coded {r : Registers} {m : RAM} {f src left : Nat} (k : Nat)
    (layout : Layout r f src left) (length : readLE m 8 (r 11+8) = left)
    (pointer : readLE m 8 (r 11) = src) :
    let kind := (m src).toNat%4
    let format := (m src).toNat/4%4
    let bytes := zstdLiteralProgram.compressedBytes format
    let word := readLE m bytes src
    let count := regenerated word bytes
    let size := compressed word bytes
    let run := (linked readLiteralsBytes (k+78) r).drive m
    1 < kind → bytes ≤ left →
    if 0 < count ∧ count ≤ r 12 ∧ size ≤ left-bytes then
      ∃ j t, k+9 ≤ j ∧ run =
        (execute rv code j (if kind = 2 then 84 else 154) t).drive
          (payloadMemory r m f src left kind bytes count size) ∧
        t 2 = f ∧ t 8 = format ∧ t 10 = r 10 ∧ t 11 = r 11 ∧ t 13 = r 13 ∧
        t 14 = src+bytes ∧ t 15 = kind ∧ t 20 = size ∧ ∀ i, fixed i → t i = r i
    else Returned r 0 run.1 ∧ run.2 = countedMemory r m f src left kind bytes count := by
  intro kind format bytes word count size run coded enough
  obtain ⟨j, s, budget, step, sp, fmt, frame, reader, record, ptr, mode, avail, extent, same⟩ :=
    drive_coded_header (k+15) layout length pointer coded enough
  have room := layout.record
  have endPtr := layout.endPtr
  by_cases ok : 0 < count ∧ count ≤ r 12 ∧ size ≤ left-bytes
  · rw [if_pos ok] at step ⊢
    let t := advanced rv s (src+bytes+size) (left-bytes-size)
    refine ⟨j-6, t, by omega, ?_, sp, fmt, frame, reader, record, ptr, mode, extent ok, ?_⟩
    · unfold run
      rw [step, show j = j-6+6 by omega, take_step, ptr, extent ok, avail, reader, mode,
        show rv.plus (src+bytes) size = src+bytes+size from Nat.mod_eq_of_lt (by omega),
        show rv.minus (left-bytes) size = left-bytes-size by
          change (left-bytes+2^64-size)%2^64 = _; omega,
        show rv.plus (r 11) 0 = r 11 from Nat.mod_eq_of_lt (by omega),
        show rv.plus (r 11) 8 = r 11+8 from Nat.mod_eq_of_lt (by omega),
        show rv.plus 0 2 = 2 from rfl, Trace.drive, Trace.drive]
      by_cases fresh : kind = 2
      · rw [if_neg (fun h => h fresh), if_pos fresh]
        rfl
      · rw [if_pos fresh, if_neg fresh]
        rfl
    · intro i hi
      rw [← same i hi]
      unfold fixed at hi
      simp only [t, advanced, put, if_neg (show i ≠ 17 by omega), if_neg (show i ≠ 16 by omega),
        if_neg (show i ≠ 12 by omega)]
  · rw [if_neg ok] at step
    rewrite [if_neg ok]
    unfold run
    rw [step, show j = j-15+15 by omega]
    apply drive_reject (m := m) (j-15) layout.room layout.stack sp layout.ret layout.fits same
    intro p lo hi
    have := layout.stable
    have := layout.apart
    unfold countedMemory consume initialMemory
    repeat' rw [store_outside _ _ _ _ _ (by omega)]

end RegScript.RVReadLiterals
