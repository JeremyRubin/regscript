import RegScript.AluTable
import RegScript.ReleaseControl

namespace RegScript.Extensions.Alu
open ReleaseControl (Frame)

/-- The high five bits of each operand choose the operation and both
selector groups. A truncated pair never acts as a SUCCESS marker. -/
def slot (x y : UInt8) : Nat := 32 * (x.toNat / 8) + y.toNat / 8

def scan (h : UInt8) (tail : Bytes) (fallback : Unit → Option Frame) : Option Frame :=
  if h.toNat / 16 = 8 then
    match tail with
    | x :: y :: rest =>
      if slot x y ≥ 996 then some (.ordinary .success)
      else some (.ordinary (.op [x,y] rest))
    | _ => none
  else fallback ()

theorem scan_other {h : UInt8} (other : h.toNat / 16 ≠ 8)
    (tail : Bytes) (fallback : Unit → Option Frame) : scan h tail fallback = fallback () := by
  simp [scan, other]

theorem scan_cases {h : UInt8} {tail : Bytes} {fallback : Unit → Option Frame} {f : Frame}
    (hit : scan h tail fallback = some f) :
    (fallback () = some f ∧ h.toNat / 16 ≠ 8) ∨ f = .ordinary .success ∨
      ∃ x y rest, tail = x :: y :: rest ∧ f = .ordinary (.op [x,y] rest) ∧
        h.toNat / 16 = 8 ∧ slot x y < 996 := by
  unfold scan at hit
  split at hit
  · split at hit
    · split at hit <;> cases hit
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨_,_,_,rfl,rfl,by assumption,by omega⟩)
    · contradiction
  exact .inl ⟨hit, by assumption⟩

private def selector (n : Nat) : UInt8 := if n = 15 then 0x30 else n.toUInt8

/-- Policy IDs identify the existing operations internally. The release
policy scanner reserves their old secondary encodings for SUCCESS. -/
def kinds : Array UInt8 := #[4,5,6,7,0x26,0x27,0x25,2,8,9]

/-- Only executed instructions check the low bits of the boolean groups.
The result gives the operation ID and its two scalar selectors. -/
def decode (x y : UInt8) : Option Bytes := do
  let entry ← aluTable[slot x y]?
  let mode := entry / 256
  let op ← kinds[mode]?
  let a := (entry / 16 % 16) * 8 + x.toNat % 8
  let b := (entry % 16) * 8 + y.toNat % 8
  guard (mode < 8 ∨ (¬ (0x12 ≤ a ∧ a ≤ 0x17) ∧ ¬ (0x12 ≤ b ∧ b ≤ 0x17)))
  return [op, selector a, selector b]

def operands (h : UInt8) (args : Bytes) : Option (UInt8 × Bytes) := do
  if h.toNat / 16 ≠ 8 then return (h, args)
  let [x,y] := args | none
  return ((0xb0 + h.toNat % 16).toUInt8, ← decode x y)

theorem operands_other {h : UInt8} (other : h.toNat / 16 ≠ 8) (args : Bytes) :
    operands h args = some (h,args) := by simp [operands, other]

end RegScript.Extensions.Alu
