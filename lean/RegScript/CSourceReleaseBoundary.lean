import RegScript.CSourceReleaseArithmetic
import RegScript.ReleasePacking

namespace RegScript.CSource.ReleaseBoundary
open VM ReleaseWords

private structure Layout where
  narrow : Nat
  width : Nat
  shortLimit : Nat
  wideLimit : Nat
  compactTag : Nat
  lastFormat : Nat

private def Layout.lines (p : Layout) (parens : Bool) :=
  let limit (s : String) := if parens then "(" ++ s ++ ")" else s
  let short := limit (toString p.shortLimit)
  let wide := limit (toString p.wideLimit ++ "U")
  [
  "static _Bool word_boundary(Machine *m, Reader *r, unsigned int kind, unsigned int dst) {",
  "    RsSpan input;",
  "    uint64_t value;",
  "    uint8_t out[9], format;",
  "    size_t size;",
  "    if (kind == P_LOAD32)",
  "        return debit(m, 1) && rs_take(&m->stream, " ++ toString p.narrow ++ ", &input) && write_word(m, dst, read_unsigned(input, 1));",
  "    if (kind == P_LOADCOMPACT)",
  "        return rs_compact(&m->stream, &value) && debit(m, 1 + (value > " ++ wide ++ ")) && write_word(m, dst, value);",
  "    if (!rs_operand(m, r, &input))",
  "        return 0;",
  "    if (kind == P_PACKCOMPACT) {",
  "        if (input.len != " ++ toString p.width ++ ")",
  "            return 0;",
  "        value = read_unsigned(input, 0);",
  "        if (value < " ++ toString p.compactTag ++ ") {",
  "            size = 1;",
  "            out[0] = (uint8_t)value;",
  "        } else {",
  "            size = value <= " ++ short ++ " ? 3 : value <= " ++ wide ++ " ? 5 : 9;",
  "            out[0] = size == 3 ? " ++ toString p.compactTag ++ " : size == 5 ? 254 : 255;",
  "            encode_unsigned(out + 1, value, size - 1, 1);",
  "        }",
  "        return debit(m, units(size, " ++ toString p.width ++ ")) && rs_write_value(m, dst, (RsSpan){out, size});",
  "    }",
  "    if (!rs_byte(r, &format) || format > " ++ toString p.lastFormat ++ ")",
  "        return 0;",
  "    if (kind == P_UNPACK) {",
  "        if (format == 0) {",
  "            if (!script_number(input, &value))",
  "                return 0;",
  "            size = encode_script_number(out, value);",
  "            if (size != input.len || (size && memcmp(out, input.data, size)))",
  "                return 0;",
  "        } else {",
  "            if (input.len > " ++ toString p.width ++ ")",
  "                return 0;",
  "            value = read_unsigned(input, format == 1);",
  "        }",
  "        return debit(m, 1 + (input.len > " ++ toString p.width ++ ")) && write_word(m, dst, value);",
  "    }",
  "    if (input.len != " ++ toString p.width ++ ")",
  "        return 0;",
  "    value = read_unsigned(input, 0);",
  "    if (format == 0) {",
  "        size = encode_script_number(out, value);",
  "    } else {",
  "        size = 0;",
  "        for (uint64_t remaining = value; remaining; remaining >>= " ++ toString p.width ++ ")",
  "            ++size;",
  "        encode_unsigned(out, value, size, format == 1);",
  "    }",
  "    return debit(m, 1 + (size > " ++ toString p.width ++ ")) && rs_write_value(m, dst, (RsSpan){out, size});",
  "}"]

private def layout : {p : Layout // [false, true].any (fun parens =>
    cHandlerLines! "policy.c" "word_boundary" == p.lines parens)} :=
  ⟨⟨4,8,65535,4294967295,253,2⟩, by decide +kernel⟩

private def compactBytes (x : UInt64) : Bytes :=
  if x.toNat < layout.val.compactTag then [x.toUInt8]
  else
    let size := if x.toNat ≤ layout.val.shortLimit then 3 else if x.toNat ≤ layout.val.wideLimit then 5 else 9
    let tag := if size = 3 then layout.val.compactTag else if size = 5 then 254 else 255
    tag.toUInt8 :: WordBytes.write (size-1) true x

private theorem compact_eq (x : UInt64) : compactBytes x = compact x := by
  simp only [compactBytes, compact, layout, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  change (if x.toNat < 253 then _ else _) = (if x.toNat < 253 then _ else _)
  by_cases a : x.toNat < 253
  · simp [a]
  by_cases b : x.toNat ≤ 65535 <;> by_cases c : x.toNat ≤ 4294967295 <;>
    simp [a, b, c, WordBytes.write_eq, word]

private def convert (e : Effects σ) (unpacking : Bool) (dst : Nat) (input : Bytes) (f : UInt8) : Step σ Unit := do
  if unpacking then
    let x ← liftM (ReleasePacking.unpackValue f input)
    e.debit (1 + if input.length > layout.val.width then 1 else 0)
    ReleaseArithmetic.put e dst x
  else
    guard (input.length = layout.val.width)
    let bs ← liftM (ReleasePacking.packValue f (WordBytes.read input false))
    e.debit (1 + if bs.length > layout.val.width then 1 else 0)
    e.write dst bs

private theorem unpack_eq (e : Effects σ) (dst : Nat) (input : Bytes) (f : UInt8) :
    convert e true dst input f = (do
      let x ← liftM (unpack f input)
      e.debit (units (max 8 input.length))
      e.write dst (word x.toNat)) := by
  simp only [convert, ↓reduceIte, ← ReleasePacking.unpackValue_eq, ReleaseArithmetic.put_eq]
  cases h : ReleasePacking.unpackValue f input with
  | none => rfl
  | some x =>
    rw [← ReleasePacking.cost _ (ReleasePacking.unpack_size h)]
    rfl

private theorem pack_eq (e : Effects σ) (dst : Nat) (input : Bytes) (f : UInt8) :
    convert e false dst input f = (do
      guard (input.length = 8)
      let bs ← liftM (pack f (unsigned input).toUInt64)
      e.debit (units (max 8 bs.length))
      e.write dst bs) := by
  simp only [convert, Bool.false_eq_true, ↓reduceIte, WordBytes.read_eq, ← ReleasePacking.packValue_eq]
  cases h : ReleasePacking.packValue f (unsigned input).toUInt64 with
  | none => rfl
  | some bs =>
    have cost := ReleasePacking.cost _ (ReleasePacking.pack_size h)
    have liftSome : (liftM (some bs) : Step σ Bytes) = pure bs := rfl
    simp only [liftSome, pure_bind, layout]
    rw [← cost]
    rfl

inductive Op where
  | load32 | loadCompact | packCompact | unpack | pack

def Op.code : Op → UInt8
  | .load32 => (cEnumValue! "P_LOAD32" : Nat).toUInt8
  | .loadCompact => (cEnumValue! "P_LOADCOMPACT" : Nat).toUInt8
  | .packCompact => (cEnumValue! "P_PACKCOMPACT" : Nat).toUInt8
  | .unpack => (cEnumValue! "P_UNPACK" : Nat).toUInt8
  | .pack => (cEnumValue! "P_PACK" : Nat).toUInt8

/-- Called only for the five kinds that dispatch to word_boundary. The
compact reader, readers of operands, debit and destination are stateful. -/
def execute (e : Effects σ) (op : Op) (dst : Nat) : Step σ Unit := do
  match op with
  | .load32 =>
    e.debit 1
    let input ← e.takeStream layout.val.narrow
    ReleaseArithmetic.put e dst (WordBytes.read input true)
  | .loadCompact =>
    let value ← e.compactStream
    e.debit (1 + if value.toNat > layout.val.wideLimit then 1 else 0)
    ReleaseArithmetic.put e dst value
  | .packCompact =>
    let input ← operand e
    guard (input.length = layout.val.width)
    let bytes := compactBytes (WordBytes.read input false)
    e.debit (units bytes.length)
    e.write dst bytes
  | .unpack | .pack =>
    let input ← operand e
    let format ← e.codeByte
    convert e (match op with | .unpack => true | _ => false) dst input format

theorem execute_eq (e : Effects σ) (op : Op) (dst : Nat) :
    execute e op dst = boundary e op.code dst := by
  cases op with
  | load32 =>
    have wrap (n : Nat) : word (n % 18446744073709551616) = word n := ReleaseArithmetic.word_mod n
    simp [execute, Op.code, boundary, layout, ReleaseArithmetic.put_eq, WordBytes.read_eq, wrap]
  | loadCompact =>
    have cost (x : UInt64) : 1 + (if x.toNat > 4294967295 then 1 else 0) = (if x ≤ 4294967295 then 1 else 2) := by
      simp only [UInt64.le_iff_toNat_le]
      change _ = (if x.toNat ≤ 4294967295 then 1 else 2)
      split <;> split <;> omega
    simp [execute, Op.code, boundary, layout, cost, ReleaseArithmetic.put_eq]
  | packCompact => simp [execute, Op.code, boundary, layout, compact_eq, WordBytes.read_eq]; rfl
  | unpack => simp [execute, Op.code, boundary, unpack_eq]
  | pack => simp [execute, Op.code, boundary, pack_eq]

end RegScript.CSource.ReleaseBoundary
