import RegScript.RV.Load.Width

namespace RegScript.RVReadLiterals
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

private def finalRegs (s : Registers) (bits twice full longer empty result : Nat) :=
  let t := put (put (put s 13 bits) 14 twice) 11 full
  put (put (put t 10 longer) 11 empty) 10 result

private theorem final_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+8) 768 s =
      let bits := a.addWord (s 14) (s 13)
      let twice := a.left (s 11) 1
      let full := a.addWord twice (s 11)
      let longer := a.ltU full (s 10)
      let empty := a.ltU bits 1
      .write 4 (a.plus (s 12) 72) (a.low bits)
        (execute a code k 128 (finalRegs s bits twice full longer empty (a.join longer empty))) := by rfl

private theorem word_sum {x y : Nat} (small : x+y < 2^31) : rv.addWord x y = x+y := by
  change addw x y = _
  rw [addw, Nat.mod_eq_of_lt (by omega : x+y < 2^32)]
  exact if_pos small

private theorem accept {count width bits : Nat} :
    rv.join (rv.ltU (3*width) count) (rv.ltU bits 1) =
      if 3*width < count ∨ bits = 0 then 1 else 0 := by
  change (sltu _ _ ||| sltu _ _) = _
  unfold sltu
  split <;> split <;> split <;> first | rfl | omega

/-- With at least six literals, only counts six and nine fill exactly
the first three streams. In that case the last stream must be empty. -/
theorem empty_fourth {count : Nat} (enough : 6 ≤ count) :
    3*zstdLiteralProgram.segment count ≤ count ∧
    (count = 3*zstdLiteralProgram.segment count ↔ count = 6 ∨ count = 9) := by
  change 3*((count+3)/4) ≤ count ∧ (count = 3*((count+3)/4) ↔ _)
  omega

/-- The last cursor is stored even when the unused stream has stray
data bits. A zero bit count passes this check for any segment size. -/
theorem drive_fourth_check {s : Registers} {lit count off top : Nat} (k : Nat) (m : RAM)
    (total : s 10 = count) (segment : s 11 = zstdLiteralProgram.segment count)
    (record : s 12 = lit) (base : s 13 = 8*off) (marker : s 14 = top)
    (small : count < 2^31) (enough : 6 ≤ count) (room : lit+92 ≤ 2^64)
    (size : off < 4000000) (byte : top < 8) :
    let bits := 8*off+top
    ∃ t, (execute rv code (k+8) 768 s).drive m =
      (execute rv code k 128 t).drive (storeLE m 4 (lit+72) bits) ∧
      t 10 = (if 3*zstdLiteralProgram.segment count < count ∨ bits = 0 then 1 else 0) ∧
      t 2 = s 2 ∧ ∀ i, fixed i → t i = s i := by
  intro bits
  let width := zstdLiteralProgram.segment count
  have bound : 3*width ≤ count := (empty_fourth enough).1
  have twice : rv.left width 1 = 2*width := by
    change slli _ _ = _
    rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : width*2^1 < 2^64)]
    omega
  have full : rv.addWord (2*width) width = 3*width :=
    (word_sum (by omega : 2*width+width < 2^31)).trans (by omega)
  have sum : rv.addWord top (8*off) = bits :=
    (word_sum (by omega : top+8*off < 2^31)).trans (Nat.add_comm ..)
  have low : rv.low bits = bits := Nat.mod_eq_of_lt (by unfold bits; omega)
  let longer := rv.ltU (3*width) count
  let empty := rv.ltU bits 1
  refine ⟨finalRegs s bits (2*width) (3*width) longer empty (rv.join longer empty),
    ?_, accept, rfl, ?_⟩
  · rw [final_step, marker, base, record, total, segment, sum,
      show rv.plus lit 72 = lit+72 from Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [low, twice, full, Trace.drive]
  intro i hi
  unfold fixed at hi
  simp only [finalRegs, put, if_neg (show i ≠ 10 by omega), if_neg (show i ≠ 11 by omega),
    if_neg (show i ≠ 13 by omega), if_neg (show i ≠ 14 by omega)]

end RegScript.RVReadLiterals
