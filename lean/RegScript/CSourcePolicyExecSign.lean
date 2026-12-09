import RegScript.CPolicyArithmetic

namespace RegScript.CSource.PolicyExec.Sign

private theorem highBit (x : UInt64) :
    (x.toNat &&& 2^63) = if x.toNat < 2^63 then 0 else 2^63 := by
  have lo := Nat.and_mod_two_pow (a := x.toNat) (b := 2^63) (n := 63)
  have hi := Nat.and_div_two_pow (a := x.toNat) (b := 2^63) (n := 63)
  have bound := x.toNat_lt
  simp only [show (2^63 : Nat) = 9223372036854775808 from rfl, show (2^64 : Nat) = 18446744073709551616 from rfl] at *
  split
  · have div : x.toNat / 9223372036854775808 = 0 := by omega
    simp [div] at hi lo
    omega
  · have div : x.toNat / 9223372036854775808 = 1 := by omega
    simp [div] at hi lo
    omega

theorem negative (x : UInt64) : ((x &&& (1 <<< (63 : UInt64))) != 0) =
    decide (x ≥ 0x8000000000000000) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
  rw [Ne, ← UInt64.toNat_inj]
  change ¬x.toNat &&& 2^63 = 0 ↔ 2^63 ≤ x.toNat
  rw [highBit]; split <;> omega

private theorem flip (x : UInt64) :
    (x ^^^ (1 <<< (63 : UInt64))).toNat = if x.toNat < 2^63 then x.toNat + 2^63 else x.toNat - 2^63 := by
  change (x.toNat ^^^ 2^63) = _
  have lo := Nat.xor_mod_two_pow (a := x.toNat) (b := 2^63) (n := 63)
  have hi := Nat.xor_div_two_pow (a := x.toNat) (b := 2^63) (n := 63)
  have bound := x.toNat_lt
  simp only [show (2^63 : Nat) = 9223372036854775808 from rfl, show (2^64 : Nat) = 18446744073709551616 from rfl] at *
  split
  · have div : x.toNat / 9223372036854775808 = 0 := by omega
    simp [div] at hi lo
    omega
  · have div : x.toNat / 9223372036854775808 = 1 := by omega
    simp [div] at hi lo
    omega

theorem less (x y : UInt64) :
    (x ^^^ (1 <<< (63 : UInt64))) < (y ^^^ (1 <<< (63 : UInt64))) ↔ x.toInt64 < y.toInt64 := by
  rw [UInt64.lt_iff_toNat_lt, flip, flip, Int64.lt_iff_toInt_lt,
    VM.CPolicyArithmetic.signed_toInt, VM.CPolicyArithmetic.signed_toInt]
  have := x.toNat_lt
  have := y.toNat_lt
  simp only [VM.CPolicyArithmetic.signed]
  split <;> split <;> omega

end RegScript.CSource.PolicyExec.Sign
