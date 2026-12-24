import RegScript.CSourceFrontend
import RegScript.CSource.Policy.WordBytes
import RegScript.CSourcePolicyExecSign
import RegScript.CSource.Policy.Code

/-! Interpret the records read from policy.c. Clang has already removed
grouping parentheses and resolved integer macros. Keep the promoted
types, short-circuit operators and original order of the calls. -/
namespace RegScript.CSource.ReleaseArithmetic
open VM ReleaseWords
open RestrictedC.Verifier (Expr Stmt Program Binding)
set_option maxRecDepth 8192
namespace IR

private def atom (sel n : Nat) : Expr → Option Nat
  | .convert .integral "int" (.load (.var "selector" "uint8_t")) => some sel
  | .enumVal "RS_REGISTERS" => some (cEnumValue! "RS_REGISTERS")
  | .num k "int" => some k
  | .load (.dot "len" "size_t" (.var "bytes" "RsSpan")) => some n
  | .convert .integral "size_t" (.num k "int") => some k
  | _ => none

private def test (sel n : Nat) : Expr → Option Bool
  | .op "||" "int" x y => do
    return (← test sel n x) || (← test sel n y)
  | .op "&&" "int" x y => do
    return (← test sel n x) && (← test sel n y)
  | .op op "int" x y => do
    let a ← atom sel n x
    let b ← atom sel n y
    match op with
    | "<" => return a < b
    | "<=" => return a ≤ b
    | ">=" => return a ≥ b
    | "!=" => return a != b
    | _ => none
  | _ => none

structure Reader where
  reject : Expr
  zero : Expr
  fallback : UInt64
  little : Bool

private def order : Expr → Option Bool
  | .convert .truth "_Bool" (.num 0 "int") => some false
  | .convert .truth "_Bool" (.num 1 "int") => some true
  | _ => none

private def reject : Stmt → Option Expr
  | .branch cond (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent => some cond
  | _ => none

private def parseReader (p : Program) : Option Reader := do
  let ⟨"numeric_operand", "_Bool", "static ", [⟨"m", "Machine *", none, none, false⟩,
    ⟨"r", "Reader *", none, none, false⟩, ⟨"out", "uint64_t *", none, none, false⟩],
    .block [.declare [⟨"selector", "uint8_t", none, none, false⟩],
      .declare [⟨"bytes", "RsSpan", none, none, false⟩], fetch, invalid,
      .eval (.op "=" "uint64_t" (.unary "*" "uint64_t" (.load (.param "out" "uint64_t *"))) rhs),
      .ret (.convert .truth "_Bool" (.num 1 "int"))]⟩ := p | none
  let .op "||" "int"
      (.unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Reader *, uint8_t *)"
        (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
        [.load (.param "r" "Reader *"), .unary "&" "uint8_t *" (.var "selector" "uint8_t")]))
      (.unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Machine *, uint8_t, RsSpan *)"
        (.fn "rs_source" "_Bool (Machine *, uint8_t, RsSpan *)"))
        [.load (.param "m" "Machine *"), .load (.var "selector" "uint8_t"),
         .unary "&" "RsSpan *" (.var "bytes" "RsSpan")])) ← reject fetch | none
  let .cond "uint64_t" testZero (.convert .integral "uint64_t" (.num k "int"))
      (.call "uint64_t" (.convert .function "uint64_t (*)(RsSpan, _Bool)"
        (.fn "read_unsigned" "uint64_t (RsSpan, _Bool)"))
        [.load (.var "bytes" "RsSpan"), endian]) := rhs | none
  return ⟨← reject invalid, testZero, k.toUInt64, ← order endian⟩

def reader := (parseReader PolicyCode.numericOperand.val).get (by rfl)

def Reader.eval (p : Reader) (sel : UInt8) (bs : Bytes) : Option UInt64 := do
  if ← test sel.toNat bs.length p.reject then failure
  else if ← test sel.toNat bs.length p.zero then return p.fallback
  else return WordBytes.read bs p.little

private def span : Expr → Option (Expr × Expr)
  | .call "_Bool" (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
    (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
    [.load (.param "m" "Machine *"), .load (.param "dst" "unsigned int"),
     .load (.literal "RsSpan" (.init "RsSpan" [.convert .noop "const uint8_t *" base, len]))] =>
    some (base, len)
  | _ => none

private def parseWriter (p : Program) : Option (Nat × Bool) := do
  let ⟨"write_word", "_Bool", "static ", [⟨"m", "Machine *", none, none, false⟩,
    ⟨"dst", "unsigned int", none, none, false⟩, ⟨"value", "uint64_t", none, none, false⟩],
    .block [.declare [⟨"out", "uint8_t[8]", none, none, false⟩],
      .eval (.call "void" (.convert .function "void (*)(uint8_t *, uint64_t, size_t, _Bool)"
        (.fn "encode_unsigned" "void (uint8_t *, uint64_t, size_t, _Bool)"))
        [.convert .array "uint8_t *" (.var "out" "uint8_t[8]"), .load (.param "value" "uint64_t"),
         .sizeOfExpr (.group (.var "out" "uint8_t[8]")), endian]),
      .ret write]⟩ := p | none
  let (.convert .array "uint8_t *" (.var "out" "uint8_t[8]"),
       .sizeOfExpr (.group (.var "out" "uint8_t[8]"))) ← span write | none
  return (8, ← order endian)

def writer := (parseWriter PolicyCode.writeWord.val).get (by rfl)

private def boolByte (value : Bool) : Expr → Option UInt8
  | .convert .integral "uint8_t" (.num n "int") => some n.toUInt8
  | .convert .integral "uint8_t" (.load (.param "value" "_Bool")) =>
    some (if value then 1 else 0)
  | _ => none

/-- The declared-bank machine takes the first return. Check that the
span covers the complete initialized array and recover each byte. -/
private def parseBool (p : Program) (value : Bool) : Option Bytes := do
  let ⟨"put_bool", "_Bool", "static ", [⟨"m", "Machine *", none, none, false⟩,
    ⟨"dst", "unsigned int", none, none, false⟩, ⟨"value", "_Bool", none, none, false⟩],
    .block (.branch (.load (.arrow "deques" "Deques *" (.load (.param "m" "Machine *"))))
      (.block [.declare [⟨"word", "uint8_t[8]", some (.init "uint8_t[8]" bytes), none, false⟩],
        .ret write]) .absent :: _)⟩ := p | none
  let (.convert .array "uint8_t *" (.var "word" "uint8_t[8]"),
       .sizeOfExpr (.group (.var "word" "uint8_t[8]"))) ← span write | none
  guard (bytes.length = 8)
  bytes.mapM (boolByte value)

def boolean (value : Bool) := (parseBool PolicyCode.putBool.val value).get (by cases value <;> rfl)

-- The high-product local variables and arithmetic operands share this
-- evaluator. Width truncation takes place at the explicit uint32_t casts.
abbrev Locals := List (String × UInt64)

def eval (env : Locals) : Expr → Option UInt64
  | .load (.param n "uint64_t") | .load (.var n "uint64_t") => env.lookup n
  | .convert .integral "uint64_t" (.cast .integral "uint32_t" x) => do
    return (← eval env x).toUInt32.toUInt64
  | .op ">>" "uint64_t" x (.num k "int") => do
    guard (k < 64)
    return (← eval env x) >>> k.toUInt64
  | .op "+" "uint64_t" x y => do return (← eval env x) + (← eval env y)
  | .op "-" "uint64_t" x y => do return (← eval env x) - (← eval env y)
  | .op "*" "uint64_t" x y => do return (← eval env x) * (← eval env y)
  | .op "^" ty x (.op "<<" shift (.num 1 one) (.num 63 "int")) => do
    guard ((ty == "unsigned long" || ty == "unsigned long long") && shift == ty && one == ty)
    return (← eval env x) ^^^ ((1 : UInt64) <<< (63 : UInt64))
  | _ => none

private def bindLocal (env : Locals) : Binding → Option Locals
  | ⟨name, "uint64_t", some rhs, none, false⟩ => do return (name, ← eval env rhs) :: env
  | _ => none

private def statements (env : Locals) : List Stmt → Option UInt64
  | .declare ds :: rest => do statements (← ds.foldlM bindLocal env) rest
  | [.ret rhs] => eval env rhs
  | _ => none

def product (x y : UInt64) : Program → Option UInt64
  | ⟨"product_high", "uint64_t", "static ", [⟨a, "uint64_t", none, none, false⟩,
     ⟨b, "uint64_t", none, none, false⟩], .block body⟩ => statements [(a,x),(b,y)] body
  | _ => none

end IR

def value (sel : UInt8) (bs : Bytes) := IR.reader.eval sel bs

theorem value_eq (sel : UInt8) (bs : Bytes) : value sel bs = numeric sel bs := by
  let i := sel.toNat
  change (if (decide (i < 15) || (decide (i ≥ 64) && decide (i ≤ 127))) && (bs.length != 8)
    then none else if decide (i ≥ 32) && decide (i < 48) then some 0
    else some (WordBytes.read bs false)) = _
  rw [WordBytes.read_eq]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, i]
  by_cases typed : sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat < 128
  · have h : sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat ≤ 127 := by omega
    by_cases width : bs.length = 8 <;> simp [numeric, typed, h, width, guard] <;> split <;> rfl
  · have h : ¬(sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat ≤ 127) := by omega
    simp [numeric, typed, h]
    split <;> rfl

def read (e : Effects σ) : Step σ UInt64 := do
  let i ← e.codeByte
  let bs ← e.source i
  liftM (value i bs)

theorem read_eq (e : Effects σ) : read e = readNumber e := by simp [read, readNumber, value_eq]

def put (e : Effects σ) (dst : Nat) (x : UInt64) : Step σ Unit :=
  e.write dst (WordBytes.write IR.writer.1 IR.writer.2 x)

theorem put_eq (e : Effects σ) (dst : Nat) (x : UInt64) : put e dst x = e.write dst (word x.toNat) := by
  change e.write dst (WordBytes.write 8 false x) = _
  simp [WordBytes.write_eq, word]

def putBool (e : Effects σ) (dst : Nat) (b : Bool) : Step σ Unit :=
  e.write dst (IR.boolean b)

theorem putBool_eq (e : Effects σ) (dst : Nat) (b : Bool) :
    putBool e dst b = e.write dst (predicate b) := by cases b <;> rfl

def high (x y : UInt64) : UInt64 := (IR.product x y PolicyCode.productHigh.val).get (by rfl)

theorem high_eq (x y : UInt64) : (high x y).toNat = x.toNat * y.toNat / 2^64 := by
  rw [← CPolicyArithmetic.highWord_correct]
  have shift (a : UInt64) : a >>> (32 : UInt64) = a / 4294967296 := by
    apply UInt64.toNat.inj
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.toNat_div]
  have interpreted : high x y =
      (let al := x.toUInt32.toUInt64
       let ah := x >>> (32 : UInt64)
       let bl := y.toUInt32.toUInt64
       let bh := y >>> (32 : UInt64)
       let mid := ah * bl + ((al * bl) >>> (32 : UInt64))
       ah * bh + (mid >>> (32 : UInt64)) + ((al * bh + mid.toUInt32.toUInt64) >>> (32 : UInt64))) := rfl
  simp only [interpreted, CPolicyArithmetic.highWord, shift]

namespace IR

private def opcode : Expr → Option Nat
  | .enumVal "P_ADD" => some (cEnumValue! "P_ADD")
  | .enumVal "P_SUB" => some (cEnumValue! "P_SUB")
  | .enumVal "P_NUMEQUAL" => some (cEnumValue! "P_NUMEQUAL")
  | .enumVal "P_LT" => some (cEnumValue! "P_LT")
  | .enumVal "P_MUL" => some (cEnumValue! "P_MUL")
  | _ => none

private def cases : List Stmt → Option (List (Nat × Expr))
  | [.fallback (.ret (.convert .truth "_Bool" (.num 0 "int")))] => some []
  | .label key (.ret rhs) :: rest => do return (← opcode key, rhs) :: (← cases rest)
  | _ => none

private def operand : Expr → Option String
  | .unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Machine *, Reader *, uint64_t *)"
    (.fn "numeric_operand" "_Bool (Machine *, Reader *, uint64_t *)"))
    [.load (.param "m" "Machine *"), .load (.param "r" "Reader *"),
     .unary "&" "uint64_t *" (.var name "uint64_t")]) => some name
  | _ => none

structure Switch where
  extra : Nat
  limit : Nat
  cost : Nat
  first : String
  second : String
  arms : List (Nat × Expr)

private def parseSwitch (p : Program) : Option Switch := do
  let ⟨"arithmetic", "_Bool", "static ", [⟨"m", "Machine *", none, none, false⟩,
      ⟨"r", "Reader *", none, none, false⟩, ⟨"kind", "unsigned int", none, none, false⟩,
      ⟨"dst", "unsigned int", none, none, false⟩],
      .block [.declare [⟨"x", "uint64_t", none, none, false⟩, ⟨"y", "uint64_t", none, none, false⟩],
        .declare [⟨"high", "uint8_t", some (.convert .integral "uint8_t" (.num 0 "int")), none, false⟩],
        charge, reads, .switch (.load (.param "kind" "unsigned int")) (.block arms)]⟩ := p | none
  let .op "&&" "int" (.op "==" "int" (.load (.param "kind" "unsigned int"))
      (.convert .integral "unsigned int" key)) (.op "||" "int"
        (.op "||" "int" byte (.op ">" "int" (.convert .integral "int"
          (.load (.var "high" "uint8_t"))) (.num limit "int"))) debit) ← reject charge | none
  let .unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Reader *, uint8_t *)"
        (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
        [.load (.param "r" "Reader *"), .unary "&" "uint8_t *" (.var "high" "uint8_t")]) := byte | none
  let .unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Machine *, size_t)"
        (.fn "debit" "_Bool (Machine *, size_t)"))
        [.load (.param "m" "Machine *"), .convert .integral "size_t" (.num cost "int")]) := debit | none
  let .op "||" "int" x y ← reject reads | none
  return ⟨← opcode key, limit, cost, ← operand x, ← operand y, ← cases arms⟩

def program := (parseSwitch PolicyCode.arithmetic.val).get (by rfl)

def position (op : UInt8) := (program.arms.map Prod.fst).idxOf? op.toNat

private def destination (dst hd : Nat) : Expr → Option Nat
  | .load (.param "dst" "unsigned int") => some dst
  | .convert .integral "unsigned int" (.load (.var "high" "uint8_t")) => some hd
  | _ => none

private def result (env : Locals) : Expr → Option UInt64
  | .call "uint64_t" (.convert .function "uint64_t (*)(uint64_t, uint64_t)"
      (.fn "product_high" "uint64_t (uint64_t, uint64_t)")) [x,y] => do
    return high (← eval env x) (← eval env y)
  | x => eval env x

private def compare (env : Locals) : Expr → Option Bool
  | .convert .truth "_Bool" (.op "==" "int" x y) => do return (← eval env x) == (← eval env y)
  | .convert .truth "_Bool" (.cond "int"
      (.load (.arrow "deques" "Deques *" (.load (.param "m" "Machine *"))))
      (.op "<" "int" x y) _) => do return (← eval env x) < (← eval env y)
  | _ => none

-- A failed service call short-circuits &&, including when high and
-- low target the same register or both target the push destination.
def perform (e : Effects σ) (dst hd : Nat) (env : Locals) : Expr → Step σ Unit
  | .convert .truth "_Bool" (.op "&&" "int"
       (.convert .integral "int" a) (.convert .integral "int" b)) => do
    perform e dst hd env a
    perform e dst hd env b
  | .call "_Bool" (.convert .function "_Bool (*)(Machine *, unsigned int, uint64_t)"
      (.fn "write_word" "_Bool (Machine *, unsigned int, uint64_t)"))
      [.load (.param "m" "Machine *"), loc, expr] => do
    put e (← liftM (destination dst hd loc)) (← liftM (result env expr))
  | .call "_Bool" (.convert .function "_Bool (*)(Machine *, unsigned int, _Bool)"
      (.fn "put_bool" "_Bool (Machine *, unsigned int, _Bool)"))
      [.load (.param "m" "Machine *"), loc, expr] => do
    putBool e (← liftM (destination dst hd loc)) (← liftM (compare env expr))
  | _ => failure

end IR

private def run (e : Effects σ) (dst hd : Nat) (index : Option Nat) (x y : UInt64) : Step σ Unit := do
  let some k := index | failure
  let some (_, rhs) := IR.program.arms[k]? | failure
  IR.perform e dst hd [(IR.program.second, y), (IR.program.first, x)] rhs

def execute (e : Effects σ) (op : UInt8) (dst : Nat) : Step σ Unit := do
  let highDst ← if op.toNat = IR.program.extra then do
    let h ← e.codeByte
    guard (h.toNat ≤ IR.program.limit)
    e.debit IR.program.cost
    pure h.toNat
  else pure 0
  let x ← read e
  let y ← read e
  run e dst highDst (IR.position op) x y

theorem word_mod (n : Nat) : word n.toUInt64.toNat = word n := by
  simpa [word, unsigned_bigEndian_mod] using bigEndian_unsigned (bigEndian n 8)

private theorem run_eq (e : Effects σ) (dst hd : Nat) (op : UInt8) (x y : UInt64) :
    run e dst hd (IR.position op) x y =
    (match op with
    | 4 => e.write dst (word (x.toNat+y.toNat))
    | 5 => e.write dst (word (x-y).toNat)
    | 6 => e.write dst (predicate (x == y))
    | 7 => e.write dst (predicate (x < y))
    | 0x20 => do e.write hd (word (x.toNat*y.toNat / 2^64)); e.write dst (word (x.toNat*y.toNat))
    | _ => failure) := by
  have table : ∀ k : Fin 256, IR.position k.val.toUInt8 =
      (match k.val.toUInt8 with
      | 4 => some 0 | 5 => some 1 | 6 => some 2 | 7 => some 3 | 32 => some 4 | _ => none) := by decide +kernel
  have route := table ⟨op.toNat,op.toNat_lt⟩
  simp at route
  rw [route]
  split
  · change put e dst (x+y) = _
    rw [put_eq, UInt64.toNat_add]
    exact congrArg (e.write dst) (word_mod _)
  · change put e dst (x-y) = _
    exact put_eq ..
  · change putBool e dst (x == y) = _
    exact putBool_eq ..
  · change putBool e dst (x < y) = _
    exact putBool_eq ..
  · change (do put e hd (high x y); put e dst (x*y)) = _
    rw [put_eq, put_eq, high_eq, UInt64.toNat_mul]
    exact congrArg (fun bytes => do e.write hd (word (x.toNat*y.toNat / 2^64)); e.write dst bytes)
      (word_mod _)
  · rfl

/-- Equality includes malformed operands, insufficient charge, aliased
destinations, and effectful bank reads and writes for arbitrary services. -/
theorem execute_eq (e : Effects σ) (op : UInt8) (dst : Nat) :
    execute e op dst = arithmetic e op dst := by
  have key : op.toNat = IR.program.extra ↔ op = 0x20 := by
    change op.toNat = (32 : UInt8).toNat ↔ _
    exact UInt8.toNat_inj
  have byte (h : UInt8) : h.toNat ≤ IR.program.limit ↔ h < 16 := by
    change h.toNat ≤ 15 ↔ h < 16
    rw [UInt8.lt_iff_toNat_lt]
    change h.toNat ≤ 15 ↔ h.toNat < 16
    omega
  simp only [execute, arithmetic, key, byte, read_eq, run_eq]
  split <;> rfl

end RegScript.CSource.ReleaseArithmetic
