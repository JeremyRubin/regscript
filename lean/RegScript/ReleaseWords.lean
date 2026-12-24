import RegScript.CPolicyEncode
import RegScript.SLHFields

/-! Release numeric semantics. Instructions read code and stream bytes, charge
ticks and access registers or banks through the machine's ordinary services.
Inline bank reads preserve the state. A result destination can push
instead of replacing a register. Failure short-circuits the continuation. -/
namespace RegScript.ReleaseWords
open VM

abbrev Step (σ α : Type) := StateT σ Option α

structure Effects (σ : Type) where
  codeByte : Step σ UInt8
  takeStream : Nat → Step σ Bytes
  compactStream : Step σ UInt64
  source : UInt8 → Step σ Bytes
  debit : Nat → Step σ Unit
  write : Nat → Bytes → Step σ Unit

def word (n : Nat) : Bytes := bigEndian n 8

/-- Packed byte predicates treat every nonzero byte, including 0x80, as true. -/
def truth (xs : Bytes) := !(xs.all (· == 0))

/-- Packed predicates have the same width and byte order as numeric operands. -/
def predicate (v : Bool) : Bytes := word (if v then 1 else 0)

def operand (e : Effects σ) : Step σ Bytes := do e.source (← e.codeByte)

def numeric (selector : UInt8) (bs : Bytes) : Option UInt64 := do
  let i := selector.toNat
  if i < 15 ∨ (64 ≤ i ∧ i < 128) then guard (bs.length = 8)
  return if 32 ≤ i ∧ i < 48 then 0 else (unsigned bs).toUInt64

def readNumber (e : Effects σ) : Step σ UInt64 := do
  let i ← e.codeByte
  let bs ← e.source i
  liftM (numeric i bs)

def arithmetic (e : Effects σ) (op : UInt8) (dst : Nat) : Step σ Unit := do
  let high ← if op = 0x20 then do
    let high ← e.codeByte
    guard (high < 16)
    e.debit 1
    pure high.toNat
  else pure 0
  let x ← readNumber e
  let y ← readNumber e
  match op with
  | 4 => e.write dst (word (x.toNat + y.toNat))
  | 5 => e.write dst (word ((x - y).toNat))
  | 6 => e.write dst (predicate (x == y))
  | 7 => e.write dst (predicate (x < y))
  | 0x20 =>
    let product := x.toNat * y.toNat
    e.write high (word (product / 2^64))
    e.write dst (word product)
  | _ => failure

/-- Zero is an empty unsigned payload. Each nonzero byte of the magnitude
up to and including the most significant byte occupies one output position. -/
def magnitudeLE (n : Nat) : Bytes :=
  if n = 0 then [] else n.toUInt8 :: magnitudeLE (n/256)
termination_by n
decreasing_by omega

def compact (x : UInt64) : Bytes :=
  if x < 253 then [x.toUInt8]
  else if x ≤ 65535 then 253 :: (bigEndian x.toNat 2).reverse
  else if x ≤ 4294967295 then 254 :: (bigEndian x.toNat 4).reverse
  else 255 :: (word x.toNat).reverse

def unpack (format : UInt8) (input : Bytes) : Option UInt64 := do
  match format with
  | 0 =>
    let x ← CPolicyWord.decodeBits input
    guard (input = CPolicyEncode.encodeBits x)
    return x
  | 1 | 2 =>
    guard (input.length ≤ 8)
    return (unsigned (if format = 1 then input.reverse else input)).toUInt64
  | _ => none

def pack (format : UInt8) (x : UInt64) : Option Bytes :=
  match format with
  | 0 => some (CPolicyEncode.encodeBits x)
  | 1 => some (magnitudeLE x.toNat)
  | 2 => some (magnitudeLE x.toNat).reverse
  | _ => none

def boundary (e : Effects σ) (op : UInt8) (dst : Nat) : Step σ Unit := do
  match op with
  | 0x2a =>
    e.debit 1
    let payload ← e.takeStream 4
    e.write dst (word (unsigned payload.reverse))
  | 0x2b =>
    let x ← e.compactStream
    e.debit (if x ≤ 4294967295 then 1 else 2)
    e.write dst (word x.toNat)
  | 0x2c =>
    let input ← operand e
    guard (input.length = 8)
    let out := compact (unsigned input).toUInt64
    e.debit (units out.length)
    e.write dst out
  | 0x2d =>
    let input ← operand e
    let x ← liftM (unpack (← e.codeByte) input)
    e.debit (units (max 8 input.length))
    e.write dst (word x.toNat)
  | 0x2e =>
    let input ← operand e
    let format ← e.codeByte
    guard (input.length = 8)
    let out ← liftM (pack format (unsigned input).toUInt64)
    e.debit (units (max 8 out.length))
    e.write dst out
  | _ => failure

end RegScript.ReleaseWords
