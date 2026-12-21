import RegScript.RV.Load.Width
import RegScript.EntropyPrograms

namespace RegScript.RVReadLiterals.Fresh
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

private def probed (s : Registers) (off ptr byte odd : Nat) :=
  put (put (put (put s 16 off) 16 ptr) 16 byte) 17 odd

private theorem load_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+5) 216 s =
      let off := a.shift (s 14) 1
      let ptr := a.plus (s 19) off
      .read 1 (a.plus ptr 0) fun b =>
        let odd := a.mask (s 14) 1
        let u := probed s off ptr b odd
        if odd ≠ 0 then execute a code k 211 u else execute a code k 221 u := by rfl

private theorem odd_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 211 s =
      execute a code k 212 (put s 16 (a.mask (s 16) 15)) := by rfl

private theorem even_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 221 s =
      execute a code k 212 (put s 16 (a.right (s 16) 4)) := by rfl

private theorem store_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 212 s =
      let i := a.plus (s 14) 1
      let t := put (put s 14 i) 15 (a.plus (s 15) 1)
      .write 1 (a.plus (s 15) 0) (a.byte (s 16))
        (if i = s 12 then execute a code k 223 t else execute a code k 216 t) := by rfl

private theorem half {x : Nat} (bound : x < 256) : rv.shift x 1 = x/2 := by
  change srlw _ _ = _
  rw [srlw, Nat.mod_eq_of_lt (by omega : x < 2^32), Nat.shiftRight_eq_div_pow]
  exact if_pos (by change x/2 < 2^31; omega)

theorem direct_bound {b : Nat → Nat} {i : Nat} (small : b (i/2) < 256) :
    huffmanProgram.directWeight b i < 16 := by
  change (if i &&& 1 = 0 then b (i/2) >>> 4 else b (i/2) &&& (2^4-1)) < 16
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  split <;> omega

/-- One iteration, including the back edge or exit. Even indices
read the high nibble and take one more instruction than odd indices. -/
theorem drive_nibble {s : Registers} {m : RAM} {src dst i count : Nat}
    (k : Nat) (b : Nat → Nat)
    (index : s 14 = i) (target : s 15 = dst+i) (source : s 19 = src) (length : s 12 = count)
    (more : i < count) (bound : count ≤ 128)
    (readable : src+i/2 < 2^64) (space : dst+count < 2^64)
    (byte : readLE m 1 (src+i/2) = b (i/2)) :
    let w := huffmanProgram.directWeight b i
    ∃ j t, k ≤ j ∧ (execute rv code (k+11) 216 s).drive m =
      (execute rv code j (if i+1 = count then 223 else 216) t).drive (storeLE m 1 (dst+i) w) ∧
      t 14 = i+1 ∧ t 15 = dst+(i+1) ∧ ∀ x, x < 14 ∨ 17 < x → t x = s x := by
  intro w
  let u := probed s (i/2) (src+i/2) (b (i/2)) (i &&& 1)
  let v := put u 16 w
  have first := load_step rv s (k+6)
  rw [index, source, half (by omega : i < 256)] at first
  dsimp only at first
  rw [show rv.plus src (i/2) = src+i/2 from Nat.mod_eq_of_lt readable,
    show rv.plus (src+i/2) 0 = src+i/2 from Nat.mod_eq_of_lt readable] at first
  have chosen : ∃ j, k+4 ≤ j ∧ (execute rv code (k+11) 216 s).drive m =
      (execute rv code j 212 v).drive m := by
    rw [first, Trace.drive, byte, show rv.mask i 1 = i &&& 1 from rfl]
    by_cases even : i &&& 1 = 0
    · refine ⟨k+4, Nat.le_refl _, ?_⟩
      rw [if_neg (fun h => h even), even_step rv u (k+4)]
      have hi : w = b (i/2) >>> 4 := if_pos even
      unfold v
      rw [hi]
      rfl
    · refine ⟨k+5, by omega, ?_⟩
      rw [if_pos even, odd_step rv u (k+5)]
      have lo : w = b (i/2) &&& 15 := if_neg even
      unfold v
      rw [lo]
      rfl
  obtain ⟨j, budget, step⟩ := chosen
  have small : b (i/2) < 256 := byte ▸ read_fits m 1 (src+i/2)
  have fits : w < 16 := direct_bound small
  have last := store_step rv v (j-4)
  rw [show j-4+4 = j by omega, show v 14 = i from index, show v 15 = dst+i from target,
    show v 12 = count from length, show v 16 = w from rfl,
    show rv.plus i 1 = i+1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (dst+i) 1 = dst+(i+1) from Nat.mod_eq_of_lt (by omega),
    show rv.plus (dst+i) 0 = dst+i from Nat.mod_eq_of_lt (by omega),
    show rv.byte w = w from Nat.mod_eq_of_lt (by omega)] at last
  refine ⟨j-4, put (put v 14 (i+1)) 15 (dst+(i+1)), by omega, ?_, rfl, rfl, ?_⟩
  · dsimp only at last
    rw [step, last, Trace.drive]
    by_cases done : i+1 = count
    · rw [if_pos done, if_pos done]
    · rw [if_neg done, if_neg done]
  intro x hx
  simp only [v, u, probed, put, if_neg (show x ≠ 14 by omega), if_neg (show x ≠ 15 by omega),
    if_neg (show x ≠ 16 by omega), if_neg (show x ≠ 17 by omega)]

end RegScript.RVReadLiterals.Fresh
