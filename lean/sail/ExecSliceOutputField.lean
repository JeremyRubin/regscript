import ExecSliceOutput

/-! Relate the one- and two-byte loads in field to the big-endian VM
  value. The single-byte path requires no following byte in memory. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open VM

variable {data : Bytes} {bit width : Nat} {a b : UInt8}

private theorem window (mid tail : Bytes) (small : width ≤ 8)
    (inside : bit/8 < data.length) (fits : bit%8 + width ≤ 8*mid.length)
    (parts : data.take (bit/8) ++ mid ++ tail = data) :
    (field (unsigned data) (8*data.length) bit width).toUInt8.toNat =
      ((unsigned mid) >>> (8*mid.length - (bit%8 + width))) &&& ((1 <<< width)-1) := by
  have align : 8*(data.take (bit/8)).length + bit%8 = bit := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]
    omega
  have localField := field_window (data.take (bit/8)) mid tail (bit%8) width fits
  rw [parts, align] at localField
  rw [localField, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have bound : 2^width ≤ 256 := Nat.pow_le_pow_right (by decide) small
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) bound)

theorem fieldOne (_w1 : 0 < width) (w8 : width ≤ 8)
    (read : data[bit/8]? = some a) (fits : width ≤ 8 - bit%8) :
    (field (unsigned data) (8*data.length) bit width).toUInt8.toNat =
      (a.toNat >>> (8 - bit%8 - width)) &&& ((1 <<< width)-1) := by
  obtain ⟨live, rfl⟩ := List.getElem?_eq_some_iff.mp read
  have parts : data.take (bit/8) ++ [data[bit/8]] ++ data.drop (bit/8+1) = data := by
    rw [List.take_append_getElem live, List.take_append_drop]
  rw [window _ _ w8 live (by simp; omega) parts, ← Nat.sub_sub]
  simp [unsigned]

theorem fieldTwo (w1 : 0 < width) (w8 : width ≤ 8)
    (read : data[bit/8]? = some a) (next : data[bit/8+1]? = some b) (cross : 8 - bit%8 < width) :
    let extra := width - (8 - bit%8)
    (field (unsigned data) (8*data.length) bit width).toUInt8.toNat =
      ((a.toNat <<< extra) ||| (b.toNat >>> (8-extra))) &&& ((1 <<< width)-1) := by
  intro extra
  obtain ⟨first, value⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨second, more⟩ := List.getElem?_eq_some_iff.mp next
  have parts : data.take (bit/8) ++ [a,b] ++ data.drop (bit/8+2) = data := by
    rw [show [a,b] = [a] ++ [b] from rfl, ← List.append_assoc, ← value, ← more,
      List.take_append_getElem first, List.take_append_getElem second, List.take_append_drop]
  rw [window _ _ w8 first (by simp; omega) parts]
  have pair : unsigned [a,b] = (a.toNat <<< 8) ||| b.toNat := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt b.toNat_lt, Nat.shiftLeft_eq]
    simp [unsigned]
  have shift : 8*[a,b].length - (bit%8+width) = 8-extra := by
    change 16 - (bit%8+width) = 8-extra
    unfold extra
    omega
  have high : a.toNat <<< 8 = a.toNat <<< extra <<< (8-extra) := by
    rw [← Nat.shiftLeft_add, show extra+(8-extra) = 8 by unfold extra; omega]
  rw [pair, shift, Nat.shiftRight_or_distrib, high, Nat.shiftLeft_shiftRight]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
