import RegScript.Verifier.IR
import RegScript.Model

/-! Execute the normalized integer readers. The input span is backed
and disjoint from the output cell. A missing value denotes a cell that
has never been written. An unsupported operation or invalid load makes
execution stuck, distinct from a C return of false. -/
namespace RegScript.CSource.WordLoop
open RestrictedC.Verifier

private inductive Cell where
  | temporary
  | output

private structure Frame where
  span : String
  bytes : Bytes
  cell : Cell

private def destination : Cell → Expr → Bool
  | .temporary, .var "value" "uint64_t" => true
  | .output, .unary "*" "uint64_t" (.load (.param "value" "uint64_t *")) => true
  | _, _ => false

private def truth (p : Bool) : UInt64 := if p then 1 else 0

/-- The only numeric promotions here are from nonnegative int and
byte values to 64-bit unsigned types. Check shift counts before using
Lean's modular shift. Array loads require a valid index. -/
private def eval (f : Frame) (index word : Option UInt64) : Expr → Option UInt64
  | .num n "int" => do
    guard (n < 2^31)
    return n.toUInt64
  | .load (.var "i" "size_t") => index
  | .load (.dot "len" "size_t" (.param p "RsSpan")) => do
    guard (p == f.span)
    return f.bytes.length.toUInt64
  | .load e => do
    guard (destination f.cell e)
    word
  | .convert .unqual "uint8_t" (.index "const uint8_t"
      (.load (.dot "data" "const uint8_t *" (.param p "RsSpan"))) atIndex) => do
    guard (p == f.span)
    return (← f.bytes[(← eval f index word atIndex).toNat]?).toUInt64
  | .convert .integral "size_t" x | .convert .integral "uint64_t" x => eval f index word x
  | .convert .truth "_Bool" x => do return truth ((← eval f index word x) != 0)
  | .op "<" "int" x y => do return truth ((← eval f index word x) < (← eval f index word y))
  | .op ">" "int" x y => do return truth ((← eval f index word x) > (← eval f index word y))
  | .op "<<" "uint64_t" x y => do
    let v ← eval f index word x
    let shift ← eval f index word y
    guard (shift < 64)
    return v <<< shift
  | .op "|" "uint64_t" x y => do return (← eval f index word x) ||| (← eval f index word y)
  | _ => none

private def assign (f : Frame) (index word : Option UInt64) : Stmt → Option UInt64
  | .eval (.op "=" "uint64_t" dst rhs) => do
    guard (destination f.cell dst)
    eval f index word rhs
  | _ => none

private def advance : Expr → UInt64 → Option UInt64
  | .unary "++" "size_t" (.var "i" "size_t"), n => some (n + 1)
  | _, _ => none

/-- Even with no iterations left, the loop must exit through its test. -/
def loop (test step : UInt64 → UInt64 → Option UInt64) (inc : UInt64 → Option UInt64)
    (index word : UInt64) (fuel : Nat) : Option UInt64 := do
  if (← test index word) = 0 then return word
  match fuel with
  | 0 => none
  | n+1 =>
    let next ← step index word
    loop test step inc (← inc index) next n

private def iterate (f : Frame) (word : UInt64) : Stmt → Option UInt64
  | .forLoop (.declare [⟨"i","size_t",some init,none,false⟩]) test inc body => do
    let index ← eval f none (some word) init
    loop (fun j v => eval f (some j) (some v) test)
      (fun j v => assign f (some j) (some v) body)
      (advance inc) index word f.bytes.length
  | _ => none

/-- Execute the local reader, including the declaration and return. -/
def direct (bytes : Bytes) (p : Program) : Option UInt64 := do
  let [⟨span,"RsSpan",none,none,false⟩] := p.params | none
  let .block [.declare [⟨"value","uint64_t",some init,none,false⟩],body,.ret result] :=
    p.body | none
  let f := Frame.mk span bytes .temporary
  let word ← iterate f (← eval f none none init) body
  eval f none (some word) result

/-- Return the C status and the last store through the pointer, if any.
On the early return the caller need not provide an initialized value. -/
def checked (bytes : Bytes) (p : Program) : Option (UInt64 × Option UInt64) := do
  let [⟨span,"RsSpan",none,none,false⟩,⟨"value","uint64_t *",none,none,false⟩] := p.params | none
  let .block [.branch test (.ret reject) .absent,init,body,.ret result] := p.body | none
  let f := Frame.mk span bytes .output
  if (← eval f none none test) != 0 then return (← eval f none none reject,none)
  let word ← iterate f (← assign f none none init) body
  return (← eval f none (some word) result,some word)

end RegScript.CSource.WordLoop
