import RegScript.CSource.Policy.Bytes
import RegScript.CSource.Policy.Truth
import RegScript.CSourceFrontend
import RegScript.CPolicyBytes
import RegScript.CPolicyScalar

namespace RegScript.CSource.ByteValues
open VM

open PolicyBytes

def limit : UInt8 := UInt8.ofNat (cEnumValue! "P_OR")
private def xorCode : UInt8 := UInt8.ofNat (cEnumValue! "P_XOR")
private def andCode : UInt8 := UInt8.ofNat (cEnumValue! "P_AND")
private def reverseCode : UInt8 := UInt8.ofNat (cEnumValue! "P_BYTEREV")
private def invertCode : UInt8 := UInt8.ofNat (cEnumValue! "P_INVERT")

/-- The C loops read both operands only in their common prefix. The
remaining bytes come from the longer operand, or from memset for AND. -/
private def binaryByte (kind : UInt8) (x y : Bytes) (i : Nat) : UInt8 :=
  if i < min x.length y.length then
    let a := x[i]?.getD 0
    let b := y[i]?.getD 0
    if kind == xorCode then rules.xor.run a b
    else if kind == andCode then rules.and.run a b else rules.or.run a b
  else if kind == andCode then rules.fill.toUInt8
  else (if x.length > y.length then x else y)[i]?.getD 0

private theorem binaryByte_eq (kind : UInt8) (x y : Bytes) (i : Nat) :
    binaryByte kind x y i =
      let a := x[i]?.getD 0
      let b := y[i]?.getD 0
      if kind == xorCode then a ^^^ b else if kind == andCode then a &&& b else a ||| b := by
  have distinct : xorCode ≠ andCode := by decide
  simp only [binaryByte, padding, operators.1, operators.2.1, operators.2.2,
    RestrictedC.Verifier.ByteOperator.run]
  split
  · rfl
  by_cases longer : x.length > y.length
  · have missing : y[i]? = none := List.getElem?_eq_none (by omega)
    simp [longer, missing]
    exact fun hx ha => (distinct (hx.symm.trans ha)).elim
  · have missing : x[i]? = none := List.getElem?_eq_none (by omega)
    simp [longer, missing]
    exact fun hx ha => (distinct (hx.symm.trans ha)).elim

def output (kind : UInt8) (len : Nat) (x y : Bytes) :=
  (List.range len).map fun i =>
    if kind == reverseCode then x[len - rules.fromEnd - i]?.getD 0
    else if kind == invertCode then ~~~(x[i]?.getD 0)
    else binaryByte kind x y i

theorem binary_eq (k : CPolicyBytes.Kind) : decide (k.code ≤ limit) = k.binary := by
  cases k <;> rfl

theorem byte_eq (k : CPolicyBytes.Kind) (x y : Bytes)
    (unary : k.binary = false → y = []) : output k.code (max x.length y.length) x y = k.output x y := by
  have len := CPolicyBytes.output_length k x y
  have n : max x.length y.length = (k.output x y).length := by
    cases bin : k.binary with
    | true => simpa [bin] using len.symm
    | false => simpa [bin, unary bin] using len.symm
  apply List.ext_getElem
  · simp [output, n]
  intro i hi hj
  have atByte := CPolicyBytes.output_byte k x y i hj
  rw [List.getElem?_eq_getElem hj] at atByte
  obtain atByte := Option.some.inj atByte
  simp [output, reversed, binaryByte_eq]
  rw [atByte]
  cases k <;> simp [CPolicyBytes.Kind.code, CPolicyBytes.byteAt, reverseCode,
    invertCode, xorCode, andCode, n]
  have complement (b : UInt8) : ~~~b = b ^^^ 255 := by
    have table : ∀ i : Fin 256, ~~~i.val.toUInt8 = i.val.toUInt8 ^^^ 255 := by decide +kernel
    simpa using table ⟨b.toNat, b.toNat_lt⟩
  exact complement _
  simp [CPolicyBytes.Kind.output]

end RegScript.CSource.ByteValues

namespace RegScript.CSource.TruthValue
open VM

/-- Model the first-byte shortcut and the OR reduction on a miss. -/
def packed (xs : Bytes) :=
  (xs.head?.getD 0 != 0) || (xs.foldl (· ||| ·) 0 != 0)

private theorem accumulated (xs : Bytes) (bits : UInt8) :
    (xs.foldl (· ||| ·) bits == 0) = ((bits == 0) && xs.all (· == 0)) := by
  induction xs generalizing bits with
  | nil => simp
  | cons x xs ih =>
    have zero : (bits ||| x == 0) = ((bits == 0) && (x == 0)) := by
      apply Bool.eq_iff_iff.mpr
      simp
    rw [List.foldl_cons, ih, zero, List.all_cons, Bool.and_assoc]

theorem packed_eq (xs : Bytes) : packed xs = !(xs.all (· == 0)) := by
  simp only [packed, bne, accumulated]
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [List.head?_cons, Option.getD_some, List.all_cons]
    cases (x == 0) <;> rfl

end RegScript.CSource.TruthValue
