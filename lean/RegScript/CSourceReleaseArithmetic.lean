import RegScript.CSourceWordBytes
import RegScript.CSourcePolicyExecSign

/-! The policy arithmetic switch is imported as an opcode-to-action table.
The actions evaluate the C word expressions and perform the writes in C
short-circuit order. The final theorem ranges over every service state,
not just successful arithmetic inputs. -/
namespace RegScript.CSource.ReleaseArithmetic
open VM ReleaseWords

private def numericLines (bankLo bankHi width zeroLo zeroEnd : Nat) := [
  "static _Bool numeric_operand(Machine *m, Reader *r, uint64_t *out) {",
  "    uint8_t selector;", "    RsSpan bytes;",
  "    if (!rs_byte(r, &selector) || !rs_source(m, selector, &bytes))",
  "        return 0;",
  s!"    if ((selector < RS_REGISTERS || (selector >= {bankLo} && selector <= {bankHi})) && bytes.len != {width})",
  "        return 0;",
  s!"    *out = selector >= {zeroLo} && selector < {zeroEnd} ? 0 : read_unsigned(bytes, 0);",
  "    return 1;", "}"]

private def numericArgs : {p : Nat × Nat × Nat × Nat × Nat //
    cHandlerLines! "policy.c" "numeric_operand" =
      numericLines p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} :=
  ⟨(64,127,8,32,48), by decide +kernel⟩

def value (sel : UInt8) (bs : Bytes) : Option UInt64 := do
  let (first, last, width, zeroLo, zeroEnd) := numericArgs.val
  let i := sel.toNat
  if (i < cEnumValue! "RS_REGISTERS" ∨ first ≤ i ∧ i ≤ last) ∧ bs.length ≠ width then failure
  return if zeroLo ≤ i ∧ i < zeroEnd then 0 else WordBytes.read bs false

theorem value_eq (sel : UInt8) (bs : Bytes) : value sel bs = numeric sel bs := by
  simp only [value, numeric, numericArgs, WordBytes.read_eq]
  by_cases typed : sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat < 128
  · have h : sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat ≤ 127 := by omega
    by_cases width : bs.length = 8 <;> simp [typed, h, width, guard]
  · have h : ¬(sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat ≤ 127) := by omega
    simp [typed, h]

def read (e : Effects σ) : Step σ UInt64 := do
  let i ← e.codeByte
  let bs ← e.source i
  liftM (value i bs)

theorem read_eq (e : Effects σ) : read e = readNumber e := by simp [read, readNumber, value_eq]

private def writerLines (n : Nat) := [
  "static _Bool write_word(Machine *m, unsigned int dst, uint64_t value) {",
  s!"    uint8_t out[{n}];", "    encode_unsigned(out, value, sizeof (out), 0);",
  "    return rs_write_value(m, dst, (RsSpan){out, sizeof (out)});", "}"]

private def wordWidth : {n : Nat // cHandlerLines! "policy.c" "write_word" = writerLines n} :=
  ⟨8, by decide +kernel⟩

def put (e : Effects σ) (dst : Nat) (x : UInt64) : Step σ Unit :=
  e.write dst (WordBytes.write wordWidth.val false x)

theorem put_eq (e : Effects σ) (dst : Nat) (x : UInt64) : put e dst x = e.write dst (word x.toNat) := by
  simp [put, WordBytes.write_eq, wordWidth, word]

private def boolLines (one : Nat) := [
  "static _Bool put_bool(Machine *m, unsigned int dst, _Bool value) {",
  s!"    uint8_t one = {one};",
  "    return rs_write_value(m, dst, (RsSpan){&one, value ? 1U : 0U});", "}"]

private def trueByte : {n : Nat // cHandlerLines! "policy.c" "put_bool" = boolLines n} :=
  ⟨1, by decide +kernel⟩

def putBool (e : Effects σ) (dst : Nat) (b : Bool) : Step σ Unit :=
  e.write dst ([trueByte.val.toUInt8].take (if b then 1 else 0))

theorem putBool_eq (e : Effects σ) (dst : Nat) (b : Bool) :
    putBool e dst b = e.write dst (boolValue b) := by cases b <;> rfl

private def highLines (n : Nat) := [
  "static uint64_t product_high(uint64_t a, uint64_t b) {",
  s!"    uint64_t al = (uint32_t)a, ah = a >> {n};",
  s!"    uint64_t bl = (uint32_t)b, bh = b >> {n};",
  s!"    uint64_t mid = ah * bl + ((al * bl) >> {n});",
  s!"    return ah * bh + (mid >> {n}) + ((al * bh + (uint32_t)mid) >> {n});", "}"]

private def limb : {n : Nat // cHandlerLines! "policy.c" "product_high" = highLines n} :=
  ⟨32, by decide +kernel⟩

def high (x y : UInt64) : UInt64 :=
  let s := limb.val.toUInt64
  let al := x.toUInt32.toUInt64
  let ah := x >>> s
  let bl := y.toUInt32.toUInt64
  let bh := y >>> s
  let mid := ah*bl + ((al*bl) >>> s)
  ah*bh + (mid >>> s) + ((al*bh + mid.toUInt32.toUInt64) >>> s)

theorem high_eq (x y : UInt64) : (high x y).toNat = x.toNat * y.toNat / 2^64 := by
  rw [← CPolicyArithmetic.highWord_correct]
  have shift (a : UInt64) : a >>> limb.val.toUInt64 = a / 4294967296 := by
    apply UInt64.toNat.inj
    simp [limb, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.toNat_div]
  simp [high, CPolicyArithmetic.highWord, shift]

open Lean Elab Term

/-- Operand reads and high-destination precharge precede every return arm.
Compile each case label and its return expression separately, so their wire
assignments, comparison kind and destination order enter the derived term. -/
private def actionTable : TermElabM (List (Nat × Nat)) := do
  let file ← getFileName
  let body ← CSource.clangDefinition "arithmetic" file "policy.c"
  let lines := body.splitOn "\n"
  let pre := ["static _Bool arithmetic(Machine *m, Reader *r, unsigned int kind, unsigned int dst) {",
    "    uint64_t x, y;", "    uint8_t high = 0;",
    "    if (kind == P_MUL && (!rs_byte(r, &high) || high > 15 || !debit(m, 1)))", "        return 0;",
    "    if (!numeric_operand(m, r, &x) || !numeric_operand(m, r, &y))", "        return 0;",
    "    switch (kind) {"]
  unless lines.take pre.length = pre do throwError "unsupported arithmetic preamble"
  let expressions := ["write_word(m, dst, x + y)", "write_word(m, dst, x - y)", "put_bool(m, dst, x == y)",
    "put_bool(m, dst, (x ^ (ONE << 63)) < (y ^ (ONE << 63)))",
    "write_word(m, high, product_high(x, y)) && write_word(m, dst, x * y)"]
  let rec arms : List String → TermElabM (List (Nat × Nat))
    | ["      default:", "        return 0;", "    }", "}"] => pure []
    | label :: stmt :: rest => do
      let some name := (label.dropPrefix? "      case ").bind (·.dropSuffix? ":")
        | throwError "unsupported arithmetic switch label {label}"
      let decl ← CSource.clangEnum name.toString file
      let ret := (((stmt.replace "(1ULL)" "ONE").replace "(1UL)" "ONE").replace "1ULL" "ONE").replace "1UL" "ONE"
      let some expr := (ret.dropPrefix? "        return ").bind (·.dropSuffix? ";")
        | throwError "unsupported arithmetic return {stmt}"
      let some tag := expressions.idxOf? expr.toString | throwError "unrecognized arithmetic expression {expr}"
      return (decl,tag) :: (← arms rest)
    | _ => throwError "unsupported arithmetic switch"
  arms (lines.drop pre.length)

elab "arithActions!" : term => do return Lean.toExpr (← actionTable)

private def run (e : Effects σ) (dst highDst : Nat) (action : Option Nat) (x y : UInt64) : Step σ Unit := do
  match action with
  | some 0 => put e dst (x+y)
  | some 1 => put e dst (x-y)
  | some 2 => putBool e dst (x == y)
  | some 3 => putBool e dst ((x ^^^ ((1 : UInt64) <<< (63 : UInt64))) < (y ^^^ ((1 : UInt64) <<< (63 : UInt64))))
  | some 4 => put e highDst (high x y); put e dst (x*y)
  | _ => failure

def execute (e : Effects σ) (op : UInt8) (dst : Nat) : Step σ Unit := do
  let highDst ← if op.toNat = cEnumValue! "P_MUL" then do
    let h ← e.codeByte
    guard (h < 16)
    e.debit 1
    pure h.toNat
  else pure 0
  let x ← read e
  let y ← read e
  run e dst highDst ((arithActions! : List (Nat × Nat)).lookup op.toNat) x y

theorem word_mod (n : Nat) : word n.toUInt64.toNat = word n := by
  simpa [word, unsigned_bigEndian_mod] using bigEndian_unsigned (bigEndian n 8)

private theorem run_eq (e : Effects σ) (dst hd : Nat) (op : UInt8) (x y : UInt64) :
    run e dst hd ((arithActions! : List (Nat × Nat)).lookup op.toNat) x y =
    (match op with
    | 4 => e.write dst (word (x.toNat+y.toNat))
    | 5 => e.write dst (word (x-y).toNat)
    | 6 => e.write dst (boolValue (x == y))
    | 7 => e.write dst (boolValue (x.toInt64 < y.toInt64))
    | 0x20 => do e.write hd (word (x.toNat*y.toNat / 2^64)); e.write dst (word (x.toNat*y.toNat))
    | _ => failure) := by
  have add : (x+y).toNat = (x.toNat+y.toNat).toUInt64.toNat := by simp [UInt64.toNat_add]
  have mul : (x*y).toNat = (x.toNat*y.toNat).toUInt64.toNat := by simp [UInt64.toNat_mul]
  have signed := PolicyExec.Sign.less x y
  have table : ∀ i : Fin 256, (arithActions! : List (Nat × Nat)).lookup i.val =
      (match i.val.toUInt8 with
      | 4 => some 0 | 5 => some 1 | 6 => some 2 | 7 => some 3 | 32 => some 4 | _ => none) := by decide +kernel
  have route := table ⟨op.toNat,op.toNat_lt⟩
  simp at route
  rw [route]
  have wrap (n : Nat) : word (n % 18446744073709551616) = word n := word_mod n
  split <;> simp_all [run, put_eq, putBool_eq, high_eq]

/-- Equality includes malformed operands, insufficient charge, aliased
destinations, and effectful bank reads and writes for arbitrary services. -/
theorem execute_eq (e : Effects σ) (op : UInt8) (dst : Nat) :
    execute e op dst = arithmetic e op dst := by
  have key : op.toNat = (cEnumValue! "P_MUL") ↔ op = 0x20 := by
    change op.toNat = (32 : UInt8).toNat ↔ _
    exact UInt8.toNat_inj
  simp only [execute, arithmetic, key, read_eq, run_eq]
  split <;> rfl

end RegScript.CSource.ReleaseArithmetic
