import RegScript.RV.Load.Single

namespace RegScript.RVReadLiterals
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

private theorem check_size (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 158 s =
      let t := put s 11 (a.plus 0 6)
      if s 20 < a.plus 0 6 then execute a code k 127 t else execute a code k 160 t := by rfl

private theorem check_count (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 160 s =
      .read 4 (a.plus (s 13) 12) fun n =>
        let count := a.signed 32 n
        let t := put s 10 count
        if count < s 11 then execute a code k 127 t else execute a code k 162 t := by rfl

private theorem write_segment (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 162 s =
      let rounded := a.plus (s 10) 3
      let width := a.shift rounded 2
      .write 4 (a.plus (s 13) 84) (a.low width) <|
      .write 4 (a.plus (s 13) 88) (a.low width)
        (execute a code k 166 (put (put s 11 rounded) 11 width)) := by rfl

private theorem quarter {count : Nat} (small : count < 2^31) :
    rv.shift (rv.plus count 3) 2 = zstdLiteralProgram.segment count := by
  change srlw ((count+3)%2^64) 2 = (count+3)/4
  rw [srlw, Nat.mod_eq_of_lt (by omega : count+3 < 2^64),
    Nat.mod_eq_of_lt (by omega : count+3 < 2^32), Nat.shiftRight_eq_div_pow]
  exact if_pos (by change (count+3)/4 < 2^31; omega)

/-- Nonzero formats require six jump bytes and at least six symbols.
The size and count branches can reach rejection with different fuel.
Only a successful check writes the segment length and availability. -/
theorem drive_jump {s : Registers} {lit size count : Nat} {m : RAM} (k : Nat)
    (format : s 8 ≠ 0) (record : s 13 = lit) (length : s 20 = size)
    (stored : readLE m 4 (lit+12) = count) (small : count < 2^31) (room : lit+92 ≤ 2^64) :
    let run := (execute rv code (k+10) 156 s).drive m
    let width := zstdLiteralProgram.segment count
    ∃ j t, k ≤ j ∧ (∀ i, i ≠ 10 → i ≠ 11 → t i = s i) ∧
      if 6 ≤ size ∧ 6 ≤ count then
        run = (execute rv code j 166 t).drive (segmentMemory m lit width) ∧
        t 10 = count ∧ t 11 = width
      else run = (execute rv code j 127 t).drive (storeLE m 4 (lit+80) 0) := by
  intro run width
  let u := put s 11 6
  have step : run = (execute rv code (k+6) (if size < 6 then 127 else 160) u).drive
      (storeLE m 4 (lit+80) 0) := by
    unfold run
    rw [select_step rv s (k+8), if_neg format, record,
      show rv.plus lit 80 = lit+80 from Nat.mod_eq_of_lt (by omega), Trace.drive,
      check_size, length]
    rw [show rv.plus 0 6 = 6 from rfl, show rv.low 0 = 0 from rfl]
    dsimp only
    by_cases short : size < 6
    · rw [if_pos short, if_pos short]
    · rw [if_neg short, if_neg short]
  by_cases short : size < 6
  · rw [if_pos short] at step
    exact ⟨k+6, u, by omega, fun _ _ h => if_neg h, by rw [if_neg (by omega)]; exact step⟩
  let v := put u 10 count
  have signed : rv.signed 32 count = count := if_pos small
  have check : run = (execute rv code (k+4) (if count < 6 then 127 else 162) v).drive
      (storeLE m 4 (lit+80) 0) := by
    rw [step, if_neg short, check_count, show u 13 = lit from record,
      show rv.plus lit 12 = lit+12 from Nat.mod_eq_of_lt (by omega), Trace.drive,
      read_other _ _ _ _ _ _ (by omega), stored]
    dsimp only
    rw [signed, show u 11 = 6 from rfl]
    by_cases few : count < 6
    · rw [if_pos few, if_pos few]
    · rw [if_neg few, if_neg few]
  by_cases few : count < 6
  · rw [if_pos few] at check
    refine ⟨k+4, v, by omega, ?_, by rw [if_neg (by omega)]; exact check⟩
    intro i a b
    simp only [v, u, put, if_neg a, if_neg b]
  refine ⟨k, put (put v 11 (rv.plus count 3)) 11 width, Nat.le_refl _, ?_, ?_⟩
  · intro i a b
    simp only [v, u, put, if_neg a, if_neg b]
  rw [if_pos (by omega)]
  refine ⟨?_, rfl, rfl⟩
  have narrow : rv.low width = width := Nat.mod_eq_of_lt (by change (count+3)/4 < 2^32; omega)
  rw [check, if_neg few, write_segment, show v 10 = count from rfl, show v 13 = lit from record,
    show rv.plus lit 84 = lit+84 from Nat.mod_eq_of_lt (by omega),
    show rv.plus lit 88 = lit+88 from Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [quarter small, narrow, Trace.drive, Trace.drive, segmentMemory]

end RegScript.RVReadLiterals
