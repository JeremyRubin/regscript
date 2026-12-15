import RegScript.CSourceFrontend
import RegScript.CPolicyBytes
import RegScript.CPolicyScalar

namespace RegScript.CSource.ByteValues
open VM

private def byteLines (capacity unit : Nat) := [
  "static _Bool byteop(Machine *m, Reader *r, unsigned int kind, unsigned int dst) {",
  "    RsSpan a, b = {0};",
  s!"    uint8_t result[{capacity}];",
  "    if (!rs_operand(m, r, &a))",
  "        return 0;",
  "    if (kind <= P_OR && !rs_operand(m, r, &b))",
  "        return 0;",
  s!"    if (!debit(m, units(a.len + b.len, {unit})))",
  "        return 0;",
  "    size_t len = a.len > b.len ? a.len : b.len;",
  "    if (kind == P_BYTEREV) {",
  "        for (size_t i = 0; i < len; ++i)",
  "            result[i] = a.data[len - 1 - i];",
  "    } else if (kind == P_INVERT) {",
  "        for (size_t i = 0; i < len; ++i)",
  "            result[i] = (uint8_t)~a.data[i];",
  "    } else {",
  "        for (size_t i = 0; i < len; ++i) {",
  "            uint8_t x = i < a.len ? a.data[i] : 0;",
  "            uint8_t y = i < b.len ? b.data[i] : 0;",
  "            switch (kind) {",
  "              case P_XOR:",
  "                result[i] = x ^ y;",
  "                break;",
  "              case P_AND:",
  "                result[i] = x & y;",
  "                break;",
  "              case P_OR:",
  "                result[i] = x | y;",
  "                break;",
  "              default:",
  "                return 0;",
  "            }",
  "        }",
  "    }",
  "    return rs_write_value(m, dst, (RsSpan){result, len});",
  "}"]

def format : {p : Nat × Nat // cHandlerLines! "policy.c" "byteop" = byteLines p.1 p.2} :=
  ⟨(520, 8), by decide +kernel⟩

def limit : UInt8 := UInt8.ofNat (cEnumValue! "P_OR")
private def xorCode : UInt8 := UInt8.ofNat (cEnumValue! "P_XOR")
private def andCode : UInt8 := UInt8.ofNat (cEnumValue! "P_AND")
private def reverseCode : UInt8 := UInt8.ofNat (cEnumValue! "P_BYTEREV")
private def invertCode : UInt8 := UInt8.ofNat (cEnumValue! "P_INVERT")

/-- Iterate over the actual C result buffer. Each out-of-range binary
operand byte reads as zero. Unary reversal indexes from the other end. -/
def output (kind : UInt8) (len : Nat) (x y : Bytes) :=
  (List.range len).map fun i =>
    if kind == reverseCode then x[len - 1 - i]?.getD 0
    else if kind == invertCode then ~~~(x[i]?.getD 0)
    else
      let a := x[i]?.getD 0
      let b := y[i]?.getD 0
      if kind == xorCode then a ^^^ b else if kind == andCode then a &&& b else a ||| b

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
  simp [output]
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

private def truthLines (sign : Nat) := [
  "static _Bool truth(RsSpan a) {",
  "    for (size_t i = 0; i < a.len; ++i) {",
  s!"        if (a.data[i] && (i + 1 < a.len || a.data[i] != {sign}))",
  "            return 1;", "    }", "    return 0;", "}"]

private def sign : {n : Nat // cHandlerLines! "policy.c" "truth" = truthLines n} :=
  ⟨128, by decide +kernel⟩

def truth : Bytes → Bool
  | [] => false
  | x :: xs => (x != 0 && (!xs.isEmpty || x != sign.val.toUInt8)) || truth xs

private theorem truth_snoc (pre : Bytes) (last : UInt8) : truth (pre ++ [last]) =
    (!pre.all (· == 0) || CPolicyScalar.truthByte last true) := by
  induction pre with
  | nil => simp [truth, sign, CPolicyScalar.truthByte]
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
