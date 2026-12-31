import Std

namespace RegScript.NanoBase.BitFacts

/-- Widening by one bit keeps the entire sum. The top bit is the
carry out of the original word. -/
theorem carry (x y : BitVec w) :
    ((0#1 ++ x) + (0#1 ++ y)).getLsbD w = decide (2^w ≤ x.toNat + y.toNat) := by
  have top := BitVec.getLsbD_last ((0#1 ++ x) + (0#1 ++ y))
  rw [show 1+w-1 = w by omega] at top
  rw [top]
  have bound : x.toNat + y.toNat < 2^(1+w) := by
    rw [Nat.pow_add, Nat.pow_one]
    have := x.isLt
    have := y.isLt
    omega
  simp only [BitVec.toNat_add, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.zero_shiftLeft, Nat.zero_or, Nat.mod_eq_of_lt bound]

theorem lt (x y : BitVec w) :
    (((0#1 ++ ~~~x) + (0#1 ++ y)).extractLsb' w 1).getLsbD 0 =
      decide (x.toNat < y.toNat) := by
  rw [BitVec.getLsbD_extractLsb', Nat.add_zero, carry, BitVec.toNat_not,
    show decide (0 < 1) = true by rfl, Bool.true_and]
  have := x.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem le (x y : BitVec w) :
    (~~~(((0#1 ++ ~~~y) + (0#1 ++ x)).extractLsb' w 1)).getLsbD 0 =
      decide (x.toNat ≤ y.toNat) := by
  rw [BitVec.getLsbD_not, lt]
  simp [← decide_not]

/-- The high bit of a widened difference records a borrow. -/
theorem noBorrow (x y : BitVec w) :
    (~~~(((0#1 ++ y) + (~~~(0#1 ++ x) + 1#(1+w))).extractLsb' w 1)).getLsbD 0 =
      decide (x.toNat ≤ y.toNat) := by
  have top := BitVec.getLsbD_last ((0#1 ++ y) - (0#1 ++ x))
  rw [show 1+w-1 = w by omega] at top
  rw [BitVec.getLsbD_not, BitVec.getLsbD_extractLsb', Nat.add_zero, ← BitVec.neg_eq_not_add,
    ← BitVec.sub_eq_add_neg, top, BitVec.toNat_sub]
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft,
    Nat.zero_or, Nat.pow_add, Nat.pow_one, show decide (0 < 1) = true by rfl, Bool.true_and]
  have := x.isLt
  have := y.isLt
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  by_cases h : x.toNat ≤ y.toNat
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem same (x y : BitVec 8) :
    (~~~(((0#1 ++ (x ^^^ y)) + 255#9).extractLsb' 8 1)).getLsbD 0 = (x == y) := by
  rw [show 255#9 = 0#1 ++ ~~~(0#8) by decide, BitVec.add_comm, le]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq, BitVec.toNat_zero, Nat.le_zero]
  exact BitVec.toNat_inj.trans BitVec.xor_eq_zero_iff

theorem mask (x : BitVec 1) (n : Nat) :
    x.replicate n = if x.getLsbD 0 then BitVec.allOnes (1*n) else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split <;> simp_all [Nat.mod_one]

/-- Decoding a valid entry word preserves both counters and the flag. -/
theorem assemble (v : BitVec 65) (valid : v.getLsbD 64) :
    1#1 ++ (v.extractLsb' 32 32 ++ v.extractLsb' 0 32) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases low : i < 32
  · rw [if_pos (by omega), BitVec.getLsbD_append, if_pos low, BitVec.getLsbD_extractLsb',
      decide_eq_true low, Bool.true_and, Nat.zero_add]
  by_cases mid : i < 64
  · rw [if_pos mid, BitVec.getLsbD_append, if_neg low, BitVec.getLsbD_extractLsb',
      decide_eq_true (by omega), Bool.true_and, Nat.add_sub_of_le (by omega)]
  · have : i = 64 := by omega
    subst i
    rw [if_neg mid, valid]
    rfl

end RegScript.NanoBase.BitFacts
