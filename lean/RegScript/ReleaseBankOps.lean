import RegScript.ReleaseMachine

namespace RegScript.ReleaseMachine

/-- Decode READ's literal, extended ULEB32, register and ordinal-relative
age forms. A register contains the complete, big-endian 64-bit word. -/
def bankAge (ord : Option Nat) (operand : UInt8) (extended : Nat) : Op Nat := do
  let n := operand.toNat
  if n < 0x40 then return n
  if n = 0xff then return extended
  if 0xc0 ≤ n ∧ n < 0xcf then
    let word ← source ord (n-0xc0).toUInt8
    guard (word.length = 8)
    return VM.unsigned word
  let ordinal ← liftM ord
  if n < 0x80 then return n-0x40+ordinal
  if n < 0xc0 then
    guard (ordinal ≤ n-0x80)
    return n-0x80-ordinal
  guard (0xd0 ≤ n ∧ n < 0xf0)
  return n-0xd0+2*ordinal

/-- Short and extended bank kinds have the same operations. READ pays
for the value it obtains; WRITE, PUSH and POP pay for the moved value. -/
def bankOp (ord : Option Nat) (dst kind id : Nat) (age : Option (UInt8 × Nat)) : Op Unit := do
  guard (dst < 15)
  let b ← bank id
  let op := if kind < 0xa0 then (kind-0x40)/16 else kind-0xa0
  match op with
  | 0 =>
    let (operand, extended) ← liftM age
    let distance ← bankAge ord operand extended
    write dst (← readBank id distance)
  | 1 | 2 =>
    let value ← source ord dst.toUInt8
    debit (VM.units value.length)
    push id (op = 1) value
  | 3 | 4 =>
    let value ← pop id (op = 4)
    debit (VM.units value.length)
    write dst value
  | 5 =>
    write dst (ReleaseWords.word b.values.length.toUInt32.toNat)
  | _ => failure

end RegScript.ReleaseMachine
