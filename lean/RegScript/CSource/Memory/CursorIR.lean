import RegScript.CSource.Clang.Verifier
import RegScript.CursorPrograms
import RegScript.Wire

namespace RegScript.CSource.CursorIR
open RestrictedC.Verifier (Expr Stmt Program)

/-- Reader offsets are natural numbers. Live readers bound the
subtraction by the span length and every accepted advance by sizeMax. -/
private def size (r : Reader) (n : Option Nat) : Expr → Option Nat
  | .load (.param "n" "size_t") => n
  | .load (.arrow "pos" "size_t" (.load (.param "r" "Reader *"))) => some r.pos
  | .load (.dot "len" "size_t" (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *")))) =>
    some r.len
  | .op "-" "size_t" x y => return (← size r n x) - (← size r n y)
  | _ => none

private def test (r : Reader) (n : Option Nat) : Expr → Option Bool
  | .op "==" "int" x y => return (← size r n x) == (← size r n y)
  | .op ">" "int" x y => return (← size r n x) > (← size r n y)
  | _ => none

/-- The inner option is a nullable pointer. Evaluate only the selected
arm so that even adding zero to a null pointer is never necessary. -/
private def address (r : Reader) (n : Option Nat) : Expr → Option (Option Nat)
  | .load (.dot "data" "const uint8_t *"
      (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *")))) => some r.data
  | .convert .nullPtr "const uint8_t *" .null => some none
  | .op "+" "const uint8_t *" base offset => do
    let some ptr ← address r n base | none
    return some (ptr + (← size r n offset))
  | .cond "const uint8_t *" cond yesArm noArm => do
    if (← address r n cond).isSome then address r n yesArm else address r n noArm
  | _ => none

private def byteStore (memory : Bytes) (r : Reader) (_ : UInt8) : Stmt → Option (Reader × UInt8)
  | .eval (.op "=" "uint8_t" (.unary "*" "uint8_t" (.load (.param "out" "uint8_t *")))
      (.convert .unqual "uint8_t" (.index "const uint8_t" data
        (.post "++" "size_t" (.arrow "pos" "size_t" (.load (.param "r" "Reader *"))))))) => do
    let some base ← address r none data | none
    let b ← memory[base + r.pos]?
    return ({ r with pos := r.pos + 1 }, b)
  | _ => none

private def spanStore (n : Nat) (r : Reader) (out : Option Span) :
    Stmt → Option (Reader × Option Span)
  | .branch (.load (.param "out" "RsSpan *"))
      (.eval (.op "=" "RsSpan" (.unary "*" "RsSpan" (.load (.param "out" "RsSpan *")))
        (.load (.literal "RsSpan" (.init "RsSpan" [data,len]))))) .absent => do
    if out.isNone then return (r,none)
    return (r,some ⟨← address r (some n) data,← size r (some n) len⟩)
  | .eval (.update "+=" "size_t" "size_t"
      (.arrow "pos" "size_t" (.load (.param "r" "Reader *"))) offset) => do
    return ({ r with pos := r.pos + (← size r (some n) offset) },out)
  | _ => none

private def result : Expr → Option Bool
  | .convert .truth "_Bool" (.num 0 "int") => some false
  | .convert .truth "_Bool" (.num 1 "int") => some true
  | _ => none

/-- On early return keep both objects as they were at the branch,
including writes from earlier statements. Falling off the end fails. -/
private def run (n : Option Nat) (store : Reader → α → Stmt → Option (Reader × α)) :
    List Stmt → Reader → α → Option (Bool × Reader × α)
  | [], _, _ => none
  | .ret e :: _, r, out => return (← result e,r,out)
  | .branch c (.ret e) .absent :: xs, r, out => do
    if ← test r n c then return (← result e,r,out)
    run n store xs r out
  | s :: xs, r, out => do
    let (next,value) ← store r out s
    run n store xs next value

def byte (memory : Bytes) (r : Reader) (out : UInt8) : Program → Option (Bool × Reader × UInt8)
  | ⟨"rs_byte","_Bool","",[⟨"r","Reader *",none,none,false⟩,
      ⟨"out","uint8_t *",none,none,false⟩],.block xs⟩ => run none (byteStore memory) xs r out
  | _ => none

def span (n : Nat) (r : Reader) (out : Option Span) : Program → Option (Bool × Reader × Option Span)
  | ⟨"rs_take","_Bool","",[⟨"r","Reader *",none,none,false⟩,⟨"n","size_t",none,none,false⟩,
      ⟨"out","RsSpan *",none,none,false⟩],.block xs⟩ => run (some n) (spanStore n) xs r out
  | _ => none

end RegScript.CSource.CursorIR
