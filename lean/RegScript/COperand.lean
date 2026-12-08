import RegScript.Common

namespace RegScript.VM

/-- The invalid tag is outside the range of a resident cell length. -/
private def sizeSpec (sel : UInt8) (inLoop : Bool) (regSize : UInt16) : UInt16 :=
  if sel.toNat < 15 then regSize
  else if 16 ≤ sel.toNat ∧ sel.toNat < 32 then 1
  else if 32 ≤ sel.toNat ∧ sel.toNat < 48 then UInt16.ofNat (sel.toNat - 32)
  else if sel.toNat = 48 ∧ inLoop = true then 1 else 65535

private def byteSpec (sel ordinal regByte : UInt8) : UInt8 :=
  if sel.toNat < 15 then regByte
  else if 16 ≤ sel.toNat ∧ sel.toNat < 32 then UInt8.ofNat (sel.toNat - 16)
  else if sel.toNat = 48 then ordinal else 0

@[export regscript_operand_size]
def operandSize (sel : UInt8) (inLoop : Bool) (regSize : UInt16) : UInt16 :=
  if sel < 15 then regSize
  else if 16 ≤ sel && sel < 32 then 1
  else if 32 ≤ sel && sel < 48 then (sel - 32).toUInt16
  else if sel == 48 && inLoop then 1 else 65535

@[export regscript_operand_byte]
def operandByte (sel ordinal regByte : UInt8) : UInt8 :=
  if sel < 15 then regByte
  else if 16 ≤ sel && sel < 32 then sel - 16
  else if sel == 48 then ordinal else 0

set_option maxRecDepth 4000 in
private theorem sizeSpec_eq (sel : UInt8) (inLoop : Bool) (size : UInt16) :
    operandSize sel inLoop size = sizeSpec sel inLoop size := by
  by_cases reg : sel < 15
  · unfold operandSize sizeSpec
    rw [if_pos reg, if_pos (show sel.toNat < 15 from reg)]
  · have table : ∀ (i : Fin 256) (b : Bool),
        operandSize i.val.toUInt8 b 0 = sizeSpec i.val.toUInt8 b 0 := by decide
    have eq := table ⟨sel.toNat, sel.toNat_lt⟩ inLoop
    simp only [Nat.toUInt8, UInt8.ofNat_toNat] at eq
    simpa only [operandSize, sizeSpec, if_neg reg,
      if_neg (show ¬sel.toNat < 15 from reg)] using eq

private theorem byteSpec_eq (sel ordinal regByte : UInt8) :
    operandByte sel ordinal regByte = byteSpec sel ordinal regByte := by
  by_cases reg : sel < 15
  · unfold operandByte byteSpec
    rw [if_pos reg, if_pos (show sel.toNat < 15 from reg)]
  have small : (16 ≤ sel.toNat ∧ sel.toNat < 32) ↔ (16 ≤ sel && sel < 32) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rfl
  have eq48 : (sel = 48) ↔ sel.toNat = 48 := UInt8.toNat_inj.symm
  unfold operandByte byteSpec
  simp only [if_neg reg, if_neg (show ¬sel.toNat < 15 from reg), small]
  split
  · rename_i h
    have lower : 16 ≤ sel := (small.mpr h).1
    have sub : (sel - 16).toNat = sel.toNat - 16 := UInt8.toNat_sub_of_le _ _ lower
    rw [← sub, UInt8.ofNat_toNat]
  · simp only [beq_iff_eq, eq48]

private def registerBytes (st : Machine) (sel : UInt8) : Bytes :=
  if h : sel.toNat < 15 then st.registers ⟨sel.toNat,h⟩ else []

theorem operandSize_correct (st : Machine) (sel ordinal : UInt8) (inLoop : Bool)
    (size : UInt16) (rep : (registerBytes st sel).length = size.toNat) (limit : size ≤ 520) :
    let n := operandSize sel inLoop size
    (st.source (if inLoop then some ordinal.toNat else none) sel).map List.length =
      if n = 65535 then none else some n.toNat := by
  rw [sizeSpec_eq]
  have noSentinel : size ≠ 65535 := by
    intro eq
    subst size
    contradiction
  have short (n : Nat) (h : n < 256) :
      (UInt16.ofNat n).toNat = n ∧ UInt16.ofNat n ≠ 65535 := by
    have hn : (UInt16.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
    refine ⟨hn, fun eq => ?_⟩
    rw [eq] at hn
    change 65535 = n at hn
    omega
  by_cases reg : sel.toNat < 15
  · simpa [sizeSpec, Machine.source, reg, noSentinel] using
      (show (st.registers ⟨sel.toNat, reg⟩).length = size.toNat by
        simpa [registerBytes, reg] using rep)
  by_cases imm : 16 ≤ sel.toNat ∧ sel.toNat < 32
  · simp [sizeSpec, Machine.source, reg, imm]
  by_cases zeros : 32 ≤ sel.toNat ∧ sel.toNat < 48
  · obtain ⟨len, ne⟩ := short (sel.toNat - 32) (by omega)
    simp [sizeSpec, Machine.source, reg, imm, zeros, ne, len]
  by_cases ord : sel.toNat = 48 <;> cases inLoop <;>
    simp [sizeSpec, Machine.source, reg, imm, zeros, ord]

theorem operandByte_correct (st : Machine) (sel ordinal : UInt8) (inLoop : Bool)
    (v : Bytes) (i : Nat)
    (read : st.source (if inLoop then some ordinal.toNat else none) sel = some v)
    (valid : i < v.length) :
    v[i] = operandByte sel ordinal ((registerBytes st sel)[i]?.getD 0) := by
  rw [byteSpec_eq]
  by_cases reg : sel.toNat < 15
  · simp [Machine.source, reg] at read
    subst v
    simp [byteSpec, registerBytes, reg, valid]
  by_cases imm : 16 ≤ sel.toNat ∧ sel.toNat < 32
  · simp [Machine.source, reg, imm] at read
    subst v
    have : i = 0 := by simpa using valid
    subst i
    simp [byteSpec, reg, imm]
  by_cases zeros : 32 ≤ sel.toNat ∧ sel.toNat < 48
  · simp [Machine.source, reg, imm, zeros] at read
    subst v
    have ne : sel.toNat ≠ 48 := by omega
    simp [byteSpec, reg, imm, ne]
  by_cases ord : sel.toNat = 48 <;> cases inLoop <;>
    simp [Machine.source, reg, imm, zeros, ord] at read
  subst v
  have : i = 0 := by simpa using valid
  subst i
  simp [byteSpec, ord]

end RegScript.VM
