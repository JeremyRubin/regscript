import RegScript.Wire

namespace RegScript.Wire

@[export regscript_span_fits]
def spanFits (length cursor count : UInt64) : Bool := count ≤ length - cursor

theorem span_at_cursor (bytes : Bytes) (length cursor count : UInt64)
    (size : bytes.length = length.toNat) (valid : cursor ≤ length) :
    span count.toNat (bytes.drop cursor.toNat) =
      if spanFits length cursor count then
        some ((bytes.drop cursor.toNat).take count.toNat, bytes.drop (cursor.toNat + count.toNat))
      else none := by
  have sub := UInt64.toNat_sub_of_le length cursor valid
  have fits : count ≤ length - cursor ↔ count.toNat ≤ (bytes.drop cursor.toNat).length := by
    rw [UInt64.le_iff_toNat_le, sub, List.length_drop, size]
  by_cases h : count.toNat ≤ (bytes.drop cursor.toNat).length
  · have n : ((bytes.drop cursor.toNat).take count.toNat).length = count.toNat := by
      rw [List.length_take, Nat.min_eq_left h]
    simp only [span, n, if_true, spanFits, decide_eq_true_eq, fits, h, List.drop_drop]
  · have n : ((bytes.drop cursor.toNat).take count.toNat).length ≠ count.toNat := by
      rw [List.length_take, Nat.min_eq_right (by omega)]; omega
    simp only [span, n, if_false, spanFits, decide_eq_true_eq, fits, h]

/-- A handler whose reads stay in this window sees the same lengths
and bytes from a prefix of the unread stream. -/
theorem prefix_covers (bytes : Bytes) (width consumed count : Nat) (h : consumed + count ≤ width) :
    (((bytes.take width).drop consumed).take count = (bytes.drop consumed).take count) ∧
      (count ≤ ((bytes.take width).drop consumed).length ↔ count ≤ (bytes.drop consumed).length) := by
  constructor
  · rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · simp only [List.length_drop, List.length_take]
    omega

end RegScript.Wire
