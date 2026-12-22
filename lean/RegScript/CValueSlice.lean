import RegScript.CValueFields

namespace RegScript.VM

theorem bigEndian_byte (n width i : Nat) (hi : i < width) :
    (bigEndian n width)[i]'(by simpa using hi) =
      UInt8.ofNat (n >>> (8 * (width - 1 - i))) := by
  simp [bigEndian, List.getElem_reverse, Nat.sub_sub]

/-- Project one output byte of the VM's arbitrary-width field. A leading
padding byte is zero. Every other byte uses at most eight source bits. -/
theorem slice_byte (value sourceBits start bits out i : Nat) (hi : i < out)
    (inRange : start + bits ≤ sourceBits) :
    (bigEndian (field value sourceBits start bits) out)[i]'(by simpa using hi) =
      let shift := 8 * (out - 1 - i)
      let n := min 8 (bits - shift)
      if bits ≤ shift then 0 else UInt8.ofNat (field value sourceBits (start + bits - shift - n) n) := by
  rw [bigEndian_byte _ _ _ hi]
  dsimp only
  generalize hsh : 8 * (out - 1 - i) = shift
  by_cases pad : bits ≤ shift
  · have lt : field value sourceBits start bits < 2 ^ shift :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) pad)
    simp [pad, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt lt]
  · simp only [if_neg pad]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', Nat.reducePow, field, Nat.shiftRight_eq_div_pow]
    have sizes : bits = shift + (bits - shift) := by omega
    have splitPow : 2 ^ bits = 2 ^ shift * 2 ^ (bits - shift) := by rw [← Nat.pow_add, ← sizes]
    rw [splitPow]
    rw [Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have align : sourceBits - (start + bits) + shift =
        sourceBits - (start + bits - shift - min 8 (bits - shift) + min 8 (bits - shift)) := by omega
    rw [align]
    by_cases whole : 8 ≤ bits - shift
    · rw [Nat.min_eq_left whole]
      change (_ % 2 ^ (bits - shift)) % 2 ^ 8 = (_ % 2 ^ 8) % 2 ^ 8
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ whole), Nat.mod_mod]
    · simp [Nat.min_eq_right (show bits - shift ≤ 8 by omega)]

theorem slice_byte_mode (v sourceBits start size out i : Nat) (hi : i < out)
    (fits : size ≤ out) (inRange : 8*start + 8*size ≤ sourceBits) :
    (bigEndian (field v sourceBits (8*start) (8*size)) out)[i]'(by simpa using hi) =
      if i < out - size then 0 else
        UInt8.ofNat (field v sourceBits (8*(start + (i - (out-size)))) 8) := by
  rw [slice_byte _ _ _ _ _ _ hi inRange]
  dsimp only
  split <;> rename_i h
  · rw [if_pos (by omega : i < out - size)]
  · rw [if_neg (by omega : ¬ i < out - size), Nat.min_eq_left (by omega)]
    congr 2
    omega

/-- In byte mode an aligned eight-bit field is the original source byte. -/
theorem slice_aligned_byte (pre tail : Bytes) (b : UInt8) :
    UInt8.ofNat (field (unsigned (pre ++ [b] ++ tail)) (8 * (pre ++ [b] ++ tail).length)
      (8 * pre.length) 8) = b := by
  have h := field_window pre [b] tail 0 8 (by simp)
  simp [field, unsigned] at h
  simp [h, field, unsigned]

theorem slice_base (ctx : Context) (iter : Option Nat) (header flags start size out : UInt8)
    (st : Machine) (source : Bytes) (ordinal : Nat) (op : header.toNat / 16 = 3)
    (lookup : st.source iter (flags &&& 63) = some source)
    (indexed : (if flags.toNat &&& 64 != 0 then iter else some 0) = some ordinal) :
    base ctx 0 iter header [flags,start,size,out] st = (do
      let unit := if flags.toNat ≥ 128 then 8 else 1
      let offset := (start.toNat + ordinal * size.toNat) * unit
      let bits := size.toNat * unit
      guard (out != 0 && bits ≤ 8 * out.toNat && offset + bits ≤ 8 * source.length)
      let paid ← st.debit (units out.toNat)
      paid.write (header.toNat % 16) (bigEndian (field (unsigned source) (8*source.length)
        offset bits) out.toNat)) := by
  by_cases h : flags.toNat &&& 64 = 0 <;> simp [h] at indexed <;> simp_all [base]

end RegScript.VM
