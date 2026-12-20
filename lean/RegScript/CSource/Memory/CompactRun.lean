import RegScript.CSource.Memory.CompactIR
import RegScript.CSource.Memory.Payload

namespace RegScript.CSource.CompactIR
open RestrictedC (CompactProgram compactProgram)

/-- Store and success are separate observations. A fully read long
form always writes a uint64_t, even if the comparison rejects it. -/
structure Reply where
  reader : Reader
  ok : Bool
  stored : Option Nat

def Reply.accept (result : Reply) : Option (Nat × Reader) := do
  guard result.ok
  return (← result.stored,result.reader)

/-- Index the borrowed payload in order. A missing byte or an
out-of-range shift has no defined result. Only the loop test ends
the read, including when the span has no bytes left. -/
def digits (p : CompactProgram) (width : Nat) : List UInt8 → Nat → UInt64 → Option UInt64
  | bytes,i,value => do
    if i ≥ width then return value
    let b :: rest := bytes | none
    let shift := p.stride * i
    guard (shift < 64)
    digits p width rest (i+1) (value ||| (b.toUInt64 <<< shift.toUInt64))
termination_by bytes _ _ => bytes

def long (p : CompactProgram) (memory : Bytes) (r : Reader) (tag : UInt8) : Option Reply := do
  guard (tag.toNat - p.marker < 32)
  let width := p.width tag
  guard (width < 2^32)
  let (ok,next,out) := Reader.take width r (some ⟨none,0⟩)
  if !ok then return ⟨next,false,none⟩
  let span ← out
  let base ← span.data
  let bytes := (memory.drop base).take span.len
  let v ← digits p width bytes 0 p.initial.toUInt64
  return ⟨next,decide (p.minimum.eval width ≤ v.toNat),some v.toNat⟩

def run (memory : Bytes) (r : Reader) (p : CompactProgram) : Option Reply := do
  let (ok,next,tag) ← Reader.load memory r 0
  if !ok then return ⟨next,false,none⟩
  if tag.toNat < p.marker then return ⟨next,true,some tag.toUInt64.toNat⟩
  long p memory next tag

theorem digits_eq (bytes : Bytes) (width i : Nat) (value : UInt64)
    (length : i + bytes.length = width) (bound : width ≤ 8) :
    (digits compactProgram width bytes i value).map UInt64.toNat =
      some (compactProgram.accumulate i value.toNat bytes) := by
  induction bytes generalizing i value with
  | nil =>
    rw [digits,if_pos (by simp at length; omega)]
    · rfl
    · simp
  | cons b rest ih =>
    simp only [List.length_cons] at length
    have shift : 8 * i < 64 := by omega
    have safe : compactProgram.stride * i < 64 := shift
    rw [digits,if_neg (by omega)]
    simp only [guard,safe,↓reduceIte,pure,bind,Option.bind_some]
    rw [ih _ _ (by omega),CompactProgram.accumulate]
    have count : (compactProgram.stride * i).toUInt64.toNat = compactProgram.stride * i :=
      Nat.mod_eq_of_lt (by omega : compactProgram.stride * i < 2^64)
    rw [UInt64.toNat_or,UInt64.toNat_shiftLeft,count,Nat.mod_eq_of_lt safe,
      UInt8.toNat_toUInt64,Nat.or_mod_two_pow,Nat.mod_eq_of_lt value.toNat_lt]

end RegScript.CSource.CompactIR
