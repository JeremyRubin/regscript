import RegScript.CSource.Policy.Bytes
import RegScript.CSource.Policy.Truth
import RegScript.CSourceFrontend
import RegScript.CPolicyBytes
import RegScript.CPolicyScalar

namespace RegScript.CSource.ByteValues
open VM

open PolicyBytes

def cost (n : Nat) := (n + (rules.divisor - 1)) / rules.divisor

theorem cost_eq (n : Nat) : cost n = units n := by rw [cost, tariff]; rfl

def limit : UInt8 := UInt8.ofNat (cEnumValue! "P_OR")
private def xorCode : UInt8 := UInt8.ofNat (cEnumValue! "P_XOR")
private def andCode : UInt8 := UInt8.ofNat (cEnumValue! "P_AND")
private def reverseCode : UInt8 := UInt8.ofNat (cEnumValue! "P_BYTEREV")
private def invertCode : UInt8 := UInt8.ofNat (cEnumValue! "P_INVERT")

/-- Iterate over the actual C result buffer. Each out-of-range binary
operand byte reads as zero. Unary reversal indexes from the other end. -/
def output (kind : UInt8) (len : Nat) (x y : Bytes) :=
  (List.range len).map fun i =>
    if kind == reverseCode then x[len - rules.fromEnd - i]?.getD 0
    else if kind == invertCode then ~~~(x[i]?.getD 0)
    else
      let a := x[i]?.getD rules.padA
      let b := y[i]?.getD rules.padB
      if kind == xorCode then rules.xor.run a b
      else if kind == andCode then rules.and.run a b else rules.or.run a b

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
  simp [output, reversed, padding.1, padding.2, operators.1, operators.2.1, operators.2.2, RestrictedC.Verifier.ByteOperator.run]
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

/-- With the packed flag set the sign-bit exception is unreachable. -/
def packed (xs : Bytes) := xs.any (· != 0)

theorem packed_eq (xs : Bytes) : packed xs = !(xs.all (· == 0)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [packed,List.any_cons,List.all_cons,Bool.not_and,bne] at *
    rw [ih]


def truth : Bytes → Bool
  | [] => false
  | x :: xs => (x != 0 && (!xs.isEmpty || x != PolicyTruth.sign)) || truth xs

private theorem truth_snoc (pre : Bytes) (last : UInt8) : truth (pre ++ [last]) =
    (!pre.all (· == 0) || CPolicyScalar.truthByte last true) := by
  induction pre with
  | nil => simp [truth, PolicyTruth.mask, CPolicyScalar.truthByte]
  | cons x pre ih =>
    have nonempty : (pre ++ [last]).isEmpty = false := by cases pre <;> rfl
    simp [truth, ih, nonempty, Bool.or_assoc, bne]

theorem truth_eq (v : Bytes) : truth v = scriptTruthy v := by
  cases rv : v.reverse with
  | nil =>
    have eq : v = [] := by simpa using congrArg List.reverse rv
    subst v
    rfl
  | cons b rest =>
    have eq : v = rest.reverse ++ [b] := by simpa using congrArg List.reverse rv
    rw [eq, truth_snoc, CPolicyScalar.truth_snoc]

end RegScript.CSource.TruthValue
