import RegScript.Base
import RegScript.SLHFields

namespace RegScript.VM

/-- The two-byte window used to observe a bit field of at most eight bits.
Both shifts in this exported oracle have public bounds smaller than 16. -/
@[export regscript_window_field]
def windowField (a b shift width : UInt8) : UInt16 :=
  ((a.toUInt16 * 256 + b.toUInt16) >>> shift.toUInt16) % (1 <<< width.toUInt16)

theorem windowField_toNat (a b shift width : UInt8) (hs : shift.toNat < 16)
    (hw : width.toNat ≤ 8) :
    (windowField a b shift width).toNat =
      ((256 * a.toNat + b.toNat) >>> shift.toNat) % 2 ^ width.toNat := by
  have ha : a.toNat < 256 := a.toNat_lt
  have hb : b.toNat < 256 := b.toNat_lt
  have hmul : a.toNat * 256 < 65536 := by omega
  have hadd : a.toNat * 256 + b.toNat < 65536 := by
    calc
      _ < a.toNat * 256 + 256 := Nat.add_lt_add_left hb _
      _ = (a.toNat + 1) * 256 := (Nat.succ_mul ..).symm
      _ ≤ 256 * 256 := Nat.mul_le_mul_right 256 ha
  have fit : 2 ^ width.toNat < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp [windowField, UInt16.toNat_shiftRight, UInt16.toNat_shiftLeft, UInt16.toNat_mod,
    UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt (show width.toNat < 16 by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul,
    Nat.mod_eq_of_lt hadd, Nat.mod_eq_of_lt fit, Nat.mul_comm 256]

/-- Prefix and suffix bytes have no effect on a field inside the middle
span. This relates a local window and a field of the VM's unbounded integer. -/
theorem field_window (pre mid tail : Bytes) (offset width : Nat)
    (fits : offset + width ≤ 8 * mid.length) :
    field (unsigned (pre ++ mid ++ tail)) (8 * (pre ++ mid ++ tail).length)
      (8 * pre.length + offset) width = field (unsigned mid) (8 * mid.length) offset width := by
  let s := 8 * mid.length - (offset + width)
  have adjust : 8 * (pre.length + mid.length + tail.length) -
      (8 * pre.length + offset + width) = 8 * tail.length + s := by dsimp [s]; omega
  rw [field, field, List.length_append, List.length_append, adjust,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, Nat.pow_mul, unsigned_append, unsigned_append]
  change (((unsigned pre * 256 ^ mid.length + unsigned mid) * 256 ^ tail.length + unsigned tail)
    / 256 ^ tail.length / 2 ^ s) % 2 ^ width = unsigned mid / 2 ^ s % 2 ^ width
  have pos : 0 < 256 ^ tail.length := Nat.pow_pos (by decide)
  rw [Nat.mul_comm _ (256 ^ tail.length), Nat.mul_add_div pos,
    Nat.div_eq_of_lt (unsigned_lt tail), Nat.add_zero]
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.pow_add]
  have divides : 2 ^ (s + width) ∣ 256 ^ mid.length := by
    change 2 ^ (s + width) ∣ (2 ^ 8) ^ mid.length
    rw [← Nat.pow_mul]
    apply Nat.pow_dvd_pow
    dsimp [s]
    omega
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd divides _),
    Nat.zero_add, Nat.mod_mod]

/-- A proper two-byte window supplies every bit that the C helper reads. -/
theorem field_two_bytes (pre tail : Bytes) (a b off width : UInt8)
    (off8 : off.toNat < 8) (w1 : 0 < width.toNat) (w8 : width.toNat ≤ 8) :
    field (unsigned (pre ++ [a,b] ++ tail)) (8 * (pre ++ [a,b] ++ tail).length)
      (8 * pre.length + off.toNat) width.toNat =
        (windowField a b (UInt8.ofNat (16 - (off.toNat + width.toNat))) width).toNat := by
  rw [field_window pre [a,b] tail _ _ (by simp; omega)]
  have small : 16 - (off.toNat + width.toNat) < 256 := by omega
  have shift : (UInt8.ofNat (16 - (off.toNat + width.toNat))).toNat =
      16 - (off.toNat + width.toNat) := Nat.mod_eq_of_lt small
  rw [windowField_toNat _ _ _ _ (by rw [shift]; omega) w8, shift]
  simp [field, unsigned, Nat.mul_comm 256]

/-- A virtual zero byte completes the final window without a C read past
the operand. The selected bits all belong to the final real byte. -/
theorem field_final_byte (pre : Bytes) (a off width : UInt8)
    (off8 : off.toNat < 8) (w1 : 0 < width.toNat) (fits : off.toNat + width.toNat ≤ 8) :
    field (unsigned (pre ++ [a])) (8 * (pre ++ [a]).length)
      (8 * pre.length + off.toNat) width.toNat =
        (windowField a 0 (UInt8.ofNat (16 - (off.toNat + width.toNat))) width).toNat := by
  have eq := field_two_bytes pre [] a 0 off width off8 w1 (by omega)
  simp only [List.append_nil] at eq
  rw [← eq]
  have extend := field_window [] (pre ++ [a]) [0] (8 * pre.length + off.toNat) width.toNat
    (by simp; omega)
  simpa [List.append_assoc] using extend.symm

end RegScript.VM
