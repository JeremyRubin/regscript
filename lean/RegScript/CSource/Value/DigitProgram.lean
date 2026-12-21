import RegScript.CSource.Dispatch.Table
import RegScript.CSource.Value.Parser
import RegScript.CSource.Value.Digits
import RegScript.CSourceCharge

namespace RegScript.CSource.DigitProgram
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384

/-- Select the same typed body through the C parser and through dispatch. -/
def imported : {p : Program // Clang.read Value.importedDigits = some p ∧
    Dispatch.lookup "digits" = some p} := by
  let body := Release.value[2]
  have mem : body ∈ Release.value := List.getElem_mem (by decide)
  have all : body ∈ Release.imports :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))
  exact ⟨body.program, Release.value_read _ mem, Dispatch.lookup_import all⟩

structure Args where
  offset : UInt8
  width : UInt8
  count : UInt8

def Args.byte (a : Args) : String → Option UInt8
  | "offset" => some a.offset
  | "width" => some a.width
  | "count" => some a.count
  | _ => none

def Args.fits (a : Args) (len : Nat) :=
  ValueDigits.fits a.offset.toNat a.width.toNat a.count.toNat len

private def reads (name : String) : Expr → Bool
  | .unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Reader *, uint8_t *)"
      (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
      [.load (.param "r" "Reader *"),.unary "&" "uint8_t *" (.var x "uint8_t")]) => x == name
  | _ => false

/-- Split the left-associated disjunction at its first four calls.
The remaining predicates are evaluated only after all reads succeed. -/
private def conditions : Expr → List Expr → Option (List Expr)
  | .op "||" "int" prev test, rest => conditions prev (test :: rest)
  | .unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan *)"
      (.fn "rs_operand" "_Bool (Machine *, Reader *, RsSpan *)"))
      [.load (.param "m" "Machine *"),.load (.param "r" "Reader *"),
       .unary "&" "RsSpan *" (.var "value" "RsSpan")]), off :: w :: n :: rest => do
    guard (reads "offset" off && reads "width" w && reads "count" n)
    return rest
  | _, _ => none

structure Body where
  tests : List Expr
  price : Expr
  fill : Stmt
  length : Expr

private def parse (p : Program) : Option Body := do
  let [⟨"m","Machine *",none,none,false⟩,⟨"r","Reader *",none,none,false⟩,
       ⟨"dst","unsigned int",none,none,false⟩] := p.params | none
  let .block [.declare [⟨"value","RsSpan",none,none,false⟩],
      .declare [⟨"offset","uint8_t",none,none,false⟩,⟨"width","uint8_t",none,none,false⟩,
        ⟨"count","uint8_t",none,none,false⟩,⟨"result","uint8_t[64]",none,none,false⟩],
      .branch (.op "||" "int" tests (.unary "!" "int" (.call "_Bool"
        (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
        [.load (.param "m" "Machine *"),price])))
        (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
      fill,.ret (.call "_Bool" (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
        (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
        [.load (.param "m" "Machine *"),.load (.param "dst" "unsigned int"),
         .load (.literal "RsSpan" (.init "RsSpan" [
           .convert .noop "const uint8_t *" (.convert .array "uint8_t *" (.var "result" "uint8_t[64]")),
           length]))])] := p.body | none
  return ⟨← conditions tests [],price,fill,length⟩

def body := (parse imported.val).get (by rfl)

/-- The only promoted signed operands are bytes and nonnegative
integer literals. The capacity test itself uses size_t arithmetic. -/
def number (abi : Charge.SizeABI) (a : Args) (len : Nat) : Expr → Option Nat
  | .load (.var x "uint8_t") => do return (← a.byte x).toNat
  | .load (.dot "len" "size_t" (.var "value" "RsSpan")) => some (len % 2^abi.bits)
  | .num n "int" => do guard (n < 2^31); return n
  | .convert .integral "int" e => number abi a len e
  | .cast .integral "size_t" e | .convert .integral "size_t" e => do
    return (← number abi a len e) % 2^abi.bits
  | .op "+" "size_t" l r => do
    return ((← number abi a len l) + (← number abi a len r)) % 2^abi.bits
  | .op "*" "size_t" l r => do
    return ((← number abi a len l) * (← number abi a len r)) % 2^abi.bits
  | _ => none

private def rejects (abi : Charge.SizeABI) (a : Args) (len : Nat) : Expr → Option Bool
  | .op "<" "int" l r => do return (← number abi a len l) < (← number abi a len r)
  | .op ">" "int" l r => do return (← number abi a len l) > (← number abi a len r)
  | _ => none

private def check (abi : Charge.SizeABI) (a : Args) (len : Nat) : List Expr → Option (Option Nat)
  | [] => do return some (← number abi a len body.price)
  | test :: rest => do
    if ← rejects abi a len test then return none
    check abi a len rest

/-- A normal rejection returns no debit request. The outer option
would also catch an unsupported predicate or price expression. -/
def charge (abi : Charge.SizeABI) (a : Args) (len : Nat) := check abi a len body.tests

theorem size_byte (abi : Charge.SizeABI) (b : UInt8) : b.toNat % 2^abi.bits = b.toNat := by
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le b.toNat_lt (by cases abi <;> decide)

theorem charge_eq (abi : Charge.SizeABI) (a : Args) {len : Nat} (small : len ≤ 520) :
    charge abi a len = some (if a.fits len then some a.count.toNat else none) := by
  let m := 2^abi.bits
  change (if decide (a.width.toNat < 1) then some none
    else if decide (a.width.toNat > 8) then some none
    else if decide (a.count.toNat < 1) then some none
    else if decide (a.count.toNat > 64) then some none
    else if decide ((a.offset.toNat % m + (a.width.toNat % m * (a.count.toNat % m)) % m) % m >
        ((8 % m) * (len % m)) % m) then some none
    else some (some (a.count.toNat % m))) = _
  have word : 2^32 ≤ m := by cases abi <;> decide
  have product := Nat.mul_le_mul (Nat.le_of_lt a.width.toNat_lt) (Nat.le_of_lt a.count.toNat_lt)
  have byte := a.offset.toNat_lt
  dsimp only [m]
  simp only [size_byte, Nat.mod_eq_of_lt (show len < 2^abi.bits by omega),
    Nat.mod_eq_of_lt (show 8 < 2^abi.bits by omega),
    Nat.mod_eq_of_lt (show a.width.toNat * a.count.toNat < 2^abi.bits by omega),
    Nat.mod_eq_of_lt (show a.offset.toNat + a.width.toNat * a.count.toNat < 2^abi.bits by omega),
    Nat.mod_eq_of_lt (show 8 * len < 2^abi.bits by omega),
    decide_eq_true_eq,Args.fits,ValueDigits.fits_iff]
  repeat' split
  all_goals first | rfl | omega

end RegScript.CSource.DigitProgram
