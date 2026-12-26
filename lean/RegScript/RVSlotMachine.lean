import RegScript.RVSlotArithmetic
import RegScript.RV64

/-! Machine arithmetic for the slot reader. The page bound ensures
that the word instructions never sign-extend a negative result. -/
namespace RegScript.RVSlot
open RV64

def x (i : Nat) := subw (slli i 3) (slli i 1)

private theorem x_eq {i : Nat} (small : i * 2048 < 4000000) : x i = scale i := by
  simp only [x, subw, slli, Nat.shiftLeft_eq, sx, scale_eq]
  rw [Nat.mod_eq_of_lt (by omega : i * 2^3 < 2^64),
    Nat.mod_eq_of_lt (by omega : i * 2^1 < 2^64),
    show i * 2^3 + 2^64 - i * 2^1 = i * 6 + 2^32 * 2^32 by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem machine_offset {i : Nat} (big : ¬i < 64) (small : i * 2048 < 4000000) :
    srlw (add (x i) (2^64 - 384)) 3 = offset i := by
  rw [x_eq small, scale_eq, offset_eq]
  rw [srlw, add, show i * 6 + (2^64 - 384) = (i - 64) * 6 + 2^64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (i - 64) * 6 < 2^64),
    Nat.mod_eq_of_lt (by omega : (i - 64) * 6 < 2^32), show 3 % 32 = 3 by decide,
    Nat.shiftRight_eq_div_pow, sx, if_pos (by omega)]

theorem machine_shift {i : Nat} (small : i * 2048 < 4000000) :
    (x i &&& 6) = shift i := by
  rw [x_eq small, shift]

theorem machine_result {i word : Nat} (hw : word < 65536) :
    add (srlw word (shift i) &&& 63) 0 = ((word >>> shift i) &&& 63) := by
  have amount : shift i ≤ 6 := Nat.and_le_right
  have fits : word >>> shift i ≤ word := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _
  have final : (word >>> shift i) &&& 63 ≤ 63 := Nat.and_le_right
  rw [srlw, Nat.mod_eq_of_lt (by omega : word < 2^32),
    Nat.mod_eq_of_lt (by omega : shift i < 32), sx, if_pos (by omega),
    add, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

theorem pair {lo hi : Nat} (hl : lo < 256) (hh : hi < 256) :
    (slli hi 8 ||| lo) = (lo ||| (hi <<< 8)) ∧ (lo ||| (hi <<< 8)) < 65536 := by
  have fits : hi <<< 8 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  rw [slli, Nat.mod_eq_of_lt fits, Nat.or_comm lo, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) hl,
    Nat.shiftLeft_eq]
  omega

end RegScript.RVSlot
