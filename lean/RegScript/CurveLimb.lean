import Std

namespace RegScript.CurveLimb

/-- Product, existing digit, and carry all fit exactly in one double-width word. -/
@[export regscript_limb_mul_add]
def mulAdd (a b digit carry : UInt32) : UInt64 :=
  a.toUInt64 * b.toUInt64 + digit.toUInt64 + carry.toUInt64

theorem mulAdd_exact (a b digit carry : UInt32) :
    (mulAdd a b digit carry).toNat = a.toNat * b.toNat + digit.toNat + carry.toNat := by
  have small (v : UInt32) : v.toNat ≤ 4294967295 := by have := v.toNat_lt; omega
  have prod := Nat.mul_le_mul (small a) (small b)
  have hd := small digit
  have hc := small carry
  have h₀ : a.toNat * b.toNat < 2^64 := by omega
  have h₁ : a.toNat * b.toNat + digit.toNat < 2^64 := by omega
  have h₂ : a.toNat * b.toNat + digit.toNat + carry.toNat < 2^64 := by omega
  simp [mulAdd, UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64,
    Nat.mod_eq_of_lt h₀, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]

/-- Bias the subtraction by one radix. The high word is one precisely
when the subtraction has no outgoing borrow. -/
@[export regscript_limb_sub]
def subBorrow (a b borrow : UInt32) : UInt64 :=
  4294967296 + a.toUInt64 - b.toUInt64 - borrow.toUInt64

theorem subBorrow_exact (a b borrow : UInt32) (input : borrow.toNat ≤ 1) :
    (subBorrow a b borrow).toNat = 2^32 + a.toNat - b.toNat - borrow.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have plus : (4294967296 + a.toUInt64).toNat = 2^32 + a.toNat := by
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, show (4294967296 : UInt64).toNat = 2^32 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have first : b.toUInt64 ≤ 4294967296 + a.toUInt64 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [plus, UInt32.toNat_toUInt64]
    omega
  have diff := UInt64.toNat_sub_of_le _ _ first
  rw [plus, UInt32.toNat_toUInt64] at diff
  have second : borrow.toUInt64 ≤ 4294967296 + a.toUInt64 - b.toUInt64 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [diff, UInt32.toNat_toUInt64]
    omega
  rw [subBorrow, UInt64.toNat_sub_of_le _ _ second, diff, UInt32.toNat_toUInt64]

/-- The Montgomery multiplier for one low digit, at radix 2³². -/
@[export regscript_limb_cancel]
def cancelDigit (digit factor : UInt32) : UInt32 := digit * factor

theorem cancelDigit_zero (digit p factor : UInt32)
    (negativeInverse : (p.toNat * factor.toNat + 1) % 2^32 = 0) :
    (digit.toNat + (cancelDigit digit factor).toNat * p.toNat) % 2^32 = 0 := by
  rw [cancelDigit, UInt32.toNat_mul]
  have reduction :
      (digit.toNat * factor.toNat % 2^32 * p.toNat) % 2^32 =
        (digit.toNat * factor.toNat * p.toNat) % 2^32 := by simp
  have factorization :
      digit.toNat + digit.toNat * factor.toNat * p.toNat =
        digit.toNat * (p.toNat * factor.toNat + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    ac_rfl
  rw [Nat.add_mod digit.toNat, reduction, ← Nat.add_mod, factorization,
    ← Nat.mul_mod_mod, negativeInverse, Nat.mul_zero, Nat.zero_mod]

end RegScript.CurveLimb
