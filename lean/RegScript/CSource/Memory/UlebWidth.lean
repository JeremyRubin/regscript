import RegScript.CSource.Memory.UlebIR

namespace RegScript.CSource.UlebIR

/-- The shift amount is in range at every active iteration. On the
last iteration the high-digit guard has already limited the input
to four bits. Neither the shift nor its count loses information. -/
theorem insert_eq (shift : UInt32) (b : UInt8) (acc : UInt32) {left : Nat}
    (schedule : shift.toNat + 7 * left = 28)
    (fits : shift.toNat = 28 → b.toNat ≤ 15) :
    (insert shift b acc).toNat = acc.toNat ||| ((b.toNat &&& 127) <<< shift.toNat) := by
  have room : (b.toNat &&& 127) <<< shift.toNat < 2^32 := by
    rw [Nat.shiftLeft_eq]
    by_cases last : shift.toNat = 28
    · have bound : b.toNat &&& 127 ≤ 15 := Nat.le_trans Nat.and_le_left (fits last)
      rw [last]
      omega
    · have bound : b.toNat &&& 127 ≤ 127 := Nat.and_le_right
      have high := Nat.pow_le_pow_right (n := 2) (by decide) (show shift.toNat ≤ 21 by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul bound high) (by decide)
  rw [insert,UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt32.toNat_and,
    UInt8.toNat_toUInt32,show (127 : UInt32).toNat = 127 by rfl,Nat.mod_eq_of_lt (show shift.toNat < 32 by omega),
    Nat.mod_eq_of_lt room]

theorem advance_eq {shift : UInt32} {left : Nat} (schedule : shift.toNat + 7 * left = 28) :
    (shift + 7).toNat = shift.toNat + 7 := by
  rw [UInt32.toNat_add,show (7 : UInt32).toNat = 7 by rfl,Nat.mod_eq_of_lt (by omega)]

theorem digit (shift : UInt32) (b : UInt8) (acc : UInt32) (valid : shift.toNat < 32) :
    sequence shift b ⟨acc,none,none⟩ plan.body =
    let next := insert shift b acc
    if shift.toNat = 28 ∧ b.toNat > 15 then some ⟨acc,none,some false⟩
    else if b.toNat < 128 then
      if shift.toNat ≠ 0 ∧ b.toNat = 0 then some ⟨next,none,some false⟩
      else some ⟨next,some next,some true⟩
    else some ⟨next,none,none⟩ := by
  have limit : shift < 32 := by simpa only [UInt32.lt_iff_toNat_lt,UInt32.reduceToNat] using valid
  rw [step shift b acc limit]
  simp only [ne_eq,gt_iff_lt,← UInt32.toNat_inj,UInt32.lt_iff_toNat_lt,
    UInt8.toNat_toUInt32,UInt32.reduceToNat]

end RegScript.CSource.UlebIR
