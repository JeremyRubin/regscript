import RegScript.RV64

/-! RV64 tests the continuation bit in two ways. The first load sign
extends the byte. Later loads shift bit seven into the sign position. -/
namespace RegScript.RVUleb
open RV64

private theorem negative {x : Nat} (fit : x < 2^64) :
    (x ^^^ 2^63) < (0 ^^^ 2^63) ↔ ¬ x < 2^63 := by
  rw [Nat.zero_xor, ← Nat.div_eq_zero_iff_lt (by decide : 0 < 2^63),
    Nat.xor_div_two_pow, Nat.div_self (by decide)]
  by_cases h : x < 2^63
  · rw [Nat.div_eq_of_lt h, Nat.zero_xor]
    simp [h]
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), Nat.xor_self]
    simp [h]

theorem signed_byte (a : Fin 256) :
    (sx 8 a.val ^^^ 2^63) < (0 ^^^ 2^63) ↔ ¬ a.val < 128 := by
  rw [negative (by unfold sx; split <;> omega)]
  unfold sx
  split <;> omega

theorem signed_low (a : Fin 256) :
    (sx 8 a.val &&& 127) = (a.val &&& 127) := by
  rw [show 127 = 2^7 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  unfold sx
  split <;> omega

theorem continuation (a : Fin 256) :
    (slli a.val 56 ^^^ 2^63) < (0 ^^^ 2^63) ↔ ¬ a.val < 128 := by
  rw [slli, Nat.shiftLeft_eq, negative (Nat.mod_lt _ (by decide))]
  omega

theorem terminal (a : Fin 256) :
    (slli a.val 56 ^^^ 2^63) ≥ (0 ^^^ 2^63) ↔ a.val < 128 := by
  rw [ge_iff_le, ← Nat.not_lt, continuation, Decidable.not_not]

theorem shift_byte (a : Fin 256) (n : Nat) (small : n ≤ 21) :
    slli (a.val &&& 127) n = ((a.val &&& 127) <<< n) := by
  rw [slli, Nat.mod_eq_of_lt]
  rw [Nat.shiftLeft_eq]
  have digit : a.val &&& 127 ≤ 127 := Nat.and_le_right
  have scale := Nat.pow_le_pow_right (by decide : 0 < 2) small
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul digit scale) (by decide)

theorem fifth (a : Fin 256) : slli a.val 28 = (a.val <<< 28) := by
  rw [slli, Nat.mod_eq_of_lt]
  rw [Nat.shiftLeft_eq]
  omega

end RegScript.RVUleb
