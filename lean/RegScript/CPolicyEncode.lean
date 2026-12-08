import RegScript.CPolicyWord

namespace RegScript.VM.CPolicyEncode
open PolicyNumber CPolicyArithmetic

@[export regscript_policy_word_negative]
def negative (w : UInt64) : Bool := w ≥ 0x8000000000000000

@[export regscript_policy_word_magnitude]
def magnitude (w : UInt64) : UInt64 := if negative w then 0 - w else w

/-- Zero signals another magnitude byte. One or two is the final width. -/
@[export regscript_policy_word_tail]
def tailWidth (m : UInt64) : UInt8 := if m < 128 then 1 else if m < 256 then 2 else 0

@[export regscript_policy_word_digit]
def digit (m : UInt64) (neg : Bool) : UInt8 :=
  if m < 128 && neg then m.toUInt8 ||| 128 else m.toUInt8

@[export regscript_policy_word_sign]
def signByte (neg : Bool) : UInt8 := if neg then 128 else 0

def chunks (m : UInt64) (neg : Bool) : Bytes :=
  if tailWidth m = 1 then [digit m neg]
  else if tailWidth m = 2 then [digit m neg, signByte neg]
  else digit m neg :: chunks (m / 256) neg
termination_by m.toNat
decreasing_by
  have bound : ¬m < 128 := by
    intro h
    simp_all [tailWidth]
  have hm := UInt64.not_lt.mp bound
  simp [UInt64.toNat_div]
  have : 128 ≤ m.toNat := UInt64.le_iff_toNat_le.mp hm
  omega

theorem chunks_eq (m : UInt64) (neg : Bool) : encodeMagnitude m.toNat neg = chunks m neg := by
  rw [encodeMagnitude.eq_def, chunks.eq_def]
  have byte : m.toNat.toUInt8 = m.toUInt8 := rfl
  by_cases small : m < 128
  · have small' : m.toNat < 128 := UInt64.lt_iff_toNat_lt.mp small
    cases neg <;> simp [small, tailWidth, digit, byte, small']
  · have small' : ¬m.toNat < 128 := fun h => small (UInt64.lt_iff_toNat_lt.mpr h)
    by_cases final : m < 256
    · have final' : m.toNat < 256 := UInt64.lt_iff_toNat_lt.mp final
      simp [small, final, small', final', tailWidth, digit, signByte, byte]
    · have final' : ¬m.toNat < 256 := fun h => final (UInt64.lt_iff_toNat_lt.mpr h)
      have div : (m / 256).toNat = m.toNat / 256 := by simp [UInt64.toNat_div]
      have ih := chunks_eq (m / 256) neg
      rw [div] at ih
      simp [small, final, small', final', tailWidth, digit, byte, ih]
termination_by m.toNat
decreasing_by simp [UInt64.toNat_div]; omega

def encodeBits (w : UInt64) : Bytes :=
  if w = 0 then [] else chunks (magnitude w) (negative w)

theorem encode_signed (w : UInt64) : encode (signed w) = encodeBits w := by
  have hw := w.toNat_lt
  have negNat : (-w).toNat = (2^64 - w.toNat) % (2^64) := by
    change (0 - w).toNat = _
    simp only [UInt64.toNat_sub]
    rfl
  have mag : (magnitude w).toNat = (signed w).natAbs := by
    simp [magnitude, negative, signed, UInt64.le_iff_toNat_le]
    split <;> split <;> omega
  have sign : negative w = decide (signed w < 0) := by
    simp [negative, signed, UInt64.le_iff_toNat_le]
    split <;> simp_all <;> omega
  have zero : signed w = 0 ↔ w = 0 := by
    constructor
    · intro eq
      apply UInt64.toNat.inj
      unfold signed at eq
      split at eq <;> change w.toNat = 0 <;> omega
    · rintro rfl
      decide +kernel
  unfold encode encodeBits
  by_cases h : w = 0
  · rw [if_pos (zero.mpr h), if_pos h]
  · simp only [zero, h, if_false]
    rw [← sign, ← mag, chunks_eq]

theorem encode_word (w : UInt64) : encodeWord (Int.ofNat w.toNat) = encodeBits w := by
  have hw := w.toNat_lt
  have uw : unsignedWord (Int.ofNat w.toNat) = w.toNat := by
    change w.toNat % (2^64) = w.toNat
    omega
  rw [encodeWord, uw]
  exact encode_signed w

end RegScript.VM.CPolicyEncode
