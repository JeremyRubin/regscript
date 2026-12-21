import RegScript.Base

namespace RegScript.VM

@[export regscript_verify_equal_charge]
def equalCharge (a b : UInt16) : UInt16 := ((if a ≤ b then b else a) + 7) / 8

theorem equalCharge_correct (a b : UInt16) (ha : a.toNat ≤ 520) (hb : b.toNat ≤ 520) :
    (equalCharge a b).toNat = units (max a.toNat b.toNat) := by
  by_cases h : a ≤ b
  · have hn := UInt16.le_iff_toNat_le.mp h
    simp [equalCharge, units, h, hn, UInt16.toNat_div, UInt16.toNat_add,
      Nat.mod_eq_of_lt (show b.toNat + 7 < 65536 by omega)]
  · have hn := UInt16.le_iff_toNat_le.mp (Std.le_of_lt (Std.not_le.mp h))
    simp [equalCharge, units, h, hn, UInt16.toNat_div, UInt16.toNat_add,
      Nat.mod_eq_of_lt (show a.toNat + 7 < 65536 by omega)]

/-- Register-selector and literal encodings decode to the same comparison.
The charge applies on successful equality as well as a mismatched operand. -/
theorem verifyEqual_base (ctx : Context) (iteration : Option Nat) (header sel : UInt8)
    (st : Machine) (left right rest : Bytes) (a b : UInt16)
    (op : header.toNat / 16 = 12)
    (leftLookup : st.source iteration (UInt8.ofNat (header.toNat % 16)) = some left)
    (encoded : if sel = 255 then
        ∃ len : UInt8, rest = len :: right ∧ right.length = len.toNat
      else rest = [] ∧ st.source iteration sel = some right)
    (asize : a.toNat = left.length) (bsize : b.toNat = right.length)
    (ca : a.toNat ≤ 520) (cb : b.toNat ≤ 520) :
    base ctx 0 iteration header (sel :: rest) st = (do
      let paid ← st.debit (equalCharge a b).toNat
      guard (left == right)
      return paid) := by
  rw [equalCharge_correct a b ca cb, asize, bsize]
  by_cases lit : sel = 255
  · simp only [lit, if_true] at encoded
    obtain ⟨len, rfl, good⟩ := encoded
    simp [base, op, leftLookup, lit, good, guard]
  · simp only [lit, if_false] at encoded
    obtain ⟨rfl, good⟩ := encoded
    simp [base, op, leftLookup, lit, good, guard]

end RegScript.VM
