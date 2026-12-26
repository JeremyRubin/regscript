import RegScript.RV64

/-! Derive the visitor's byte offset and unsigned count from the
    page-aligned mask and the two zero-extension shifts. -/
namespace RegScript.RVPagedMatch
open RV64

theorem start_mask {pos : Nat} (cap : pos ≤ 4000000) :
    rv.mask pos (2^64-2048) = pos/2048*2048 := by
  have parts : pos = ((pos/2048) <<< 11) ||| (pos%2048) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    omega
  have low : pos%2048 &&& (2^64-2048) = 0 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod pos 11, Nat.and_assoc]
    exact Nat.and_zero pos
  change pos &&& (2^64-2048) = _
  conv => lhs; lhs; rw [parts]
  rw [Nat.and_or_distrib_right, low, Nat.or_zero, show 2^64-2048 = (2^53-1) <<< 11 by decide,
    ← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_of_lt_two_pow (by omega),
    Nat.shiftLeft_eq]

theorem extend_word {n : Nat} (cap : n ≤ 4000000) :
    rv.right (rv.left n 32) 32 = n := by
  change (slli n 32 >>> 32) = _
  rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  omega

end RegScript.RVPagedMatch
