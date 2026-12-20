import RegScript.CSource.Memory.LiteralIR

namespace RegScript.CSource.PolicyScan
open RestrictedC.Verifier (Expr Stmt)
open PolicyRead (Outcome)

structure Services where
  byte : Reader → Option (UInt8 × Reader)
  compact : Reader → Option (Nat × Reader)
  take : Nat → Reader → Option Reader
  literal : Nat → Reader → Option (Option Reader)

def services (max : Nat) (memory : Bytes) : Services :=
  ⟨Reader.byte? memory,PolicyRead.compact? memory,Reader.take?,LiteralIR.skip max⟩

structure State where
  reader : Reader
  width : Option UInt8 := none
  selector : Option UInt8 := none
  n : Option Nat := none
  arity : Option Nat := none

def save := cEnumValue! "SIGSITE_SAVE"

/-- The only variable product in the switch uses a promoted byte. -/
def number (s : State) : Expr → Option Nat
  | .num n "int" | .num n "unsigned int" => some n
  | .enumVal "SIGSITE_SAVE" => some save
  | .load (.var "width" "uint8_t") => s.width.map UInt8.toNat
  | .load (.var "selector" "uint8_t") => s.selector.map UInt8.toNat
  | .load (.var "n" "uint64_t") => s.n
  | .load (.var "arity" "unsigned int") => s.arity
  | .convert .integral "size_t" e | .convert .integral "int" e
  | .convert .integral "unsigned int" e | .convert .integral "uint64_t" e => number s e
  | .op "*" "unsigned int" x y => return ((← number s x) * (← number s y)) % 2^32
  | _ => none

/-- The scanner discards the cursor on a failed call. With no state
left, only an INVALID return is defined. A second read, or a return
that needs a cursor, cannot silently succeed. -/
def reply (s : Option State) := (s.isSome,s)

def call (services : Services) (s : State) : Expr → Option (Bool × Option State)
  | .call "_Bool" (.convert .function "_Bool (*)(Reader *, uint8_t *)"
      (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
      [.load (.param "r" "Reader *"),.unary "&" "uint8_t *" (.var dst "uint8_t")] => do
    match dst with
    | "width" => return reply ((services.byte s.reader).map fun (b,r) =>
        {s with width := some b,reader := r})
    | "selector" => return reply ((services.byte s.reader).map fun (b,r) =>
        {s with selector := some b,reader := r})
    | _ => none
  | .call "_Bool" (.convert .function "_Bool (*)(Reader *, uint64_t *)"
      (.fn "rs_compact" "_Bool (Reader *, uint64_t *)"))
      [.load (.param "r" "Reader *"),.unary "&" "uint64_t *" (.var "n" "uint64_t")] =>
    return reply ((services.compact s.reader).map fun (v,r) => {s with n := some v,reader := r})
  | .call "_Bool" (.convert .function "_Bool (*)(Reader *, size_t, RsSpan *)"
      (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
      [.load (.param "r" "Reader *"),size,.convert .nullPtr "RsSpan *" .null] => do
    return reply ((services.take (← number s size) s.reader).map fun r => {s with reader := r})
  | .call "_Bool" (.convert .function "_Bool (*)(Reader *, uint64_t)"
      (.fn "skip_literal" "_Bool (Reader *, uint64_t)"))
      [.load (.param "r" "Reader *"),size] => do
    let out ← services.literal (← number s size) s.reader
    return reply (out.map fun r => {s with reader := r})
  | _ => none

def test (services : Services) (s : State) : Expr → Option (Bool × Option State)
  | .op "&&" "int" x y => do
    let (ok,next) ← test services s x
    if ok then test services (← next) y else return (false,next)
  | .op "||" "int" x y => do
    let (ok,next) ← test services s x
    if ok then return (true,next) else test services (← next) y
  | .unary "!" "int" e => do
    let (ok,next) ← test services s e
    return (!ok,next)
  | .convert .integral "int" e => test services s e
  | .op "<=" "int" x y => return (decide ((← number s x) ≤ (← number s y)),some s)
  | .op "!=" "int" x y => return ((← number s x) != (← number s y),some s)
  | e@(.call ..) => call services s e
  | e => return ((← number s e) != 0,some s)

abbrev Result := Option (Option Outcome)

def status (s : Option State) : Expr → Result
  | .enumVal "INVALID" => some none
  | .enumVal "COMPLETE" => return some (.complete (← s).reader)
  | .enumVal "SUCCESS_MARKER" => return some (.marker (← s).reader)
  | _ => none

def finish (services : Services) (s : Option State) : Expr → Result
  | .convert .integral "Outcome" (.cond "int" c left right) => do
    let (ok,next) ← test services (← s) c
    status next (if ok then left else right)
  | .convert .integral "Outcome" value => status s value
  | _ => none

/-- The outer option detects a missing value or unsupported instruction.
Only a C return can produce an ordinary scanner result. -/
def run (services : Services) : List Stmt → State → Result
  | .branch c (.ret e) .absent :: rest,s => do
    let (ok,next) ← test services s c
    if ok then finish services next e else run services rest (← next)
  | .eval (.op "=" "unsigned int" (.var "arity" "unsigned int") e) :: rest,s => do
    run services rest {s with arity := some (← number s e)}
  | [.ret e],s => finish services (some s) e
  | _,_ => none

end RegScript.CSource.PolicyScan
