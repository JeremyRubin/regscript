import RegScript.ReleaseMachine

namespace RegScript.ReleaseMachine

/-- Decode READ's literal, two-byte, ULEB32, register and ordinal-relative
age forms. A register contains the complete, big-endian 64-bit word. -/
def bankAge (ord : Option Nat) (operand : UInt8) (extended : Nat) : Op Nat := do
  let n := operand.toNat
  if n < 0x40 then return n
  if 0xf0 ≤ n ∧ n ≤ 0xf7 then return 64 + (n-0xf0) + 8 * extended.toUInt8.toNat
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

def replace (id age : Nat) (value : Bytes) : Op Unit := do
  let b ← bank id
  guard (age < b.values.length ∧ b.shape.accepts value)
  setBank id {b with values := b.values.set (b.values.length-1-age) value}

def pushFront (id : Nat) (value : Bytes) : Op Unit := do
  let b ← bank id
  guard (b.values.length < b.shape.capacity ∧ b.shape.accepts value)
  setBank id {b with values := value :: b.values}

/-- Short and extended bank kinds have the same operations. READ pays
for the value it obtains; WRITE, PUSH and POP pay for the moved value. -/
def bankOp (ord : Option Nat) (dst kind id : Nat) (age : Option (UInt8 × Nat)) : Op Unit := do
  guard (dst < 15)
  let front := kind == 0xa2 && (id &&& 64) != 0
  let id := if front then id &&& 0xbf else id
  let n ← bankCount id
  let op := if front then 7 else if kind < 0xa0 then (kind-0x40)/16 else kind-0xa0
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
    write dst (ReleaseWords.word n.toUInt32.toNat)
  | 6 =>
    let (operand, extended) ← liftM age
    let distance ← bankAge ord operand extended
    let value ← source ord dst.toUInt8
    debit (VM.units value.length)
    replace id distance value
  | 7 =>
    let value ← source ord dst.toUInt8
    debit (VM.units value.length)
    pushFront id value
  | _ => failure

end RegScript.ReleaseMachine
