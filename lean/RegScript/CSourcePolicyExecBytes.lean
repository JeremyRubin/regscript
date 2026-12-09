import RegScript.CSourcePolicyExecCursor
import RegScript.CPolicyBytes

namespace RegScript.CSource.PolicyExec
open VM MixedExec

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

private def format : {p : Nat × Nat // cHandlerLines! "policy.c" "byteop" = byteLines p.1 p.2} :=
  ⟨(520, 8), by decide +kernel⟩

private def limit : UInt8 := UInt8.ofNat (cEnumValue! "P_OR")
private def xorCode : UInt8 := UInt8.ofNat (cEnumValue! "P_XOR")
private def andCode : UInt8 := UInt8.ofNat (cEnumValue! "P_AND")
private def reverseCode : UInt8 := UInt8.ofNat (cEnumValue! "P_BYTEREV")
private def invertCode : UInt8 := UInt8.ofNat (cEnumValue! "P_INVERT")

/-- Iterate over the actual C result buffer. Each out-of-range binary
operand byte reads as zero. Unary reversal indexes from the other end. -/
private def output (kind : UInt8) (len : Nat) (x y : Bytes) :=
  (List.range len).map fun i =>
    if kind == reverseCode then x[len - 1 - i]?.getD 0
    else if kind == invertCode then ~~~(x[i]?.getD 0)
    else
      let a := x[i]?.getD 0
      let b := y[i]?.getD 0
      if kind == xorCode then a ^^^ b else if kind == andCode then a &&& b else a ||| b

private theorem binary_eq (k : CPolicyBytes.Kind) : decide (k.code ≤ limit) = k.binary := by
  cases k <;> rfl

private theorem byte_eq (k : CPolicyBytes.Kind) (x y : Bytes)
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

def byteOp (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (kind : UInt8) :=
  inputs e s ord (kind ≤ limit) fun a b next => do
    let w ← pay (Charge.spanUnits e.abi (borrowLen a + borrowLen b) format.val.2) next.work
    let len := if borrowLen a > borrowLen b then borrowLen a else borrowLen b
    guard (len ≤ format.val.1)
    writeBytes e {next with work := w} dst (output kind len (a.bytes next.cells.memory) (b.bytes next.cells.memory))

theorem keepsByteOp (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (kind : UInt8) :
    KeepsSpan s (byteOp e s ord dst kind) := by
  apply keepsInputs
  intro a b t
  apply keepBind
  intro w
  exact keepBind _ _ fun _ => keepsWrite _ _ _ _

theorem byteOp_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (k : CPolicyBytes.Kind) (a b : UInt8) (tail : Bytes) (frame : ExecFrame) (offset : Nat)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = (if k.binary then [a,b] else [a]) ++ tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail sizeMax budget) (byteOp e s ord dst k.code)
      (policy e.ctx frame offset dst (CPolicyBytes.args k a b) (view e s)) := by
  rw [CPolicyBytes.policy_eq, ← ordinal]
  unfold byteOp
  rw [binary_eq]
  apply inputs_eq e s ord k.binary a b tail good wire
  intro code x y bx bys endCode valid vx vy ex ey boundX boundY unary
  rw [borrowLen_eq vx, borrowLen_eq vy, ex, ey, show format.val.2 = 8 from rfl,
    spanUnits_pair _ _ (by omega)]
  apply relBind (pay_eq e {s with code} _ valid small)
  intro w vm h
  have n : (if bx.length > bys.length then bx.length else bys.length) = max bx.length bys.length := by
    split <;> omega
  have bounded : max bx.length bys.length ≤ format.val.1 := by change _ ≤ 520; omega
  simp only [n, guard, bounded, ↓reduceIte, pure, bind, Option.bind_some, ← h.2, byte_eq k bx bys unary]
  simpa only [endCode] using writeBytes_eq e {s with code, work := w} dst (k.output bx bys) h.1

end RegScript.CSource.PolicyExec
