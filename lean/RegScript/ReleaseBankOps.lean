import RegScript.ReleaseMachine
import RegScript.ReleaseControl

namespace RegScript.ReleaseMachine

/-- Decode READ's literal, two-byte, ULEB32, register and ordinal-relative
age forms. A register contains the complete, little-endian 64-bit word. -/
def bankAge (ord : Option Nat) (operand : UInt8) (extended : Nat) : Op Nat := do
  let n := operand.toNat
  if n < 0x40 then return n
  if 0xf0 ≤ n ∧ n ≤ 0xf7 then return 64 + (n-0xf0) + 8 * extended.toUInt8.toNat
  if n = 0xff then return extended
  if 0xc0 ≤ n ∧ n < 0xcf then
    let word ← source ord (n-0xc0).toUInt8
    guard (word.length = 8)
    return VM.unsigned word.reverse
  let ordinal ← liftM ord
  if n < 0x80 then return n-0x40+ordinal
  if n < 0xc0 then
    guard (ordinal ≤ n-0x80)
    return n-0x80-ordinal
  guard (0xd0 ≤ n ∧ n < 0xf0)
  return n-0xd0+2*ordinal

/-- The C cursor updates its uint32 slot only when the following access
can succeed. A live deque age always fits this slot. -/
theorem live_age_word (next : Int) (count : Nat) (bounded : count ≤ 2^32) :
    (0 ≤ next ∧ next < 2^32) ∧ next.toNat < count ↔ 0 ≤ next ∧ next.toNat < count := by
  omega

/-- The directory scan has checked the binding. The following access
checks the resolved age against the live count, even for a bare read. -/
def moveCursor (selector n : Nat) : Op Nat := do
  let slot := (selector-1)/2
  let ages := (← get).ages
  let previous ← liftM ages[slot]?
  let next := if selector % 2 = 1 then ReleaseBatch.nextAge previous n else (n : Int)
  guard (0 ≤ next ∧ next < 2^32)
  modify fun s => {s with ages := ages.set slot next.toNat}
  return next.toNat

def resolveAge (ord : Option Nat) : ReleaseControl.BankAge → Op Nat
  | .indexed operand extended => bankAge ord operand extended
  | .cursor selector argument => moveCursor selector argument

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
def bankOp (ord : Option Nat) (dst kind id : Nat) (age : Option ReleaseControl.BankAge) : Op Unit := do
  guard (dst < 15)
  let front := kind == 0xa2 && (id &&& 64) != 0
  let id := if front then id &&& 0xbf else id
  let n ← bankCount id
  let op := if front then 7 else if kind < 0xa0 then (kind-0x40)/16 else kind-0xa0
  match op with
  | 0 =>
    let distance ← resolveAge ord (← liftM age)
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
    let distance ← resolveAge ord (← liftM age)
    let value ← source ord dst.toUInt8
    debit (VM.units value.length)
    replace id distance value
  | 7 =>
    let value ← source ord dst.toUInt8
    debit (VM.units value.length)
    pushFront id value
  | _ => failure

end RegScript.ReleaseMachine
