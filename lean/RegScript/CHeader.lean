import RegScript.Preflight

namespace RegScript.Wire.CHeader

private inductive Action where
  | invalid | marker | base | loop
  | policy (format : UInt8)

@[inline] private def classify (header kind : UInt8) (hasKind : Bool) : Action :=
  let op := (header / 16).toNat
  if op = 2 || op = 8 || op = 15 || (op = 5 && header != 0x50) || header = 0xcf then .marker
  else if op = 5 then .loop
  else if op != 11 then .base
  else if !hasKind then .invalid
  else if header != 0xb0 && CPolicyFrame.requiresZero kind then .marker
  else .policy (CPolicyFrame.format kind)

/-- 0 is truncation, 1 is a marker, 2 an ordinary base instruction,
3 a repeat, and 4 through 12 are the policy framing-table entries. -/
@[export regscript_header_action]
def action (header kind : UInt8) (hasKind : Bool) : UInt16 :=
  match classify header kind hasKind with
  | .invalid => 0 | .marker => 1 | .base => 2 | .loop => 3
  | .policy fmt => 4 + fmt.toUInt16

def fromAction (header : UInt8) (tail : Bytes) : Option Frame :=
  match classify header (tail.headD 0) (!tail.isEmpty) with
  | .invalid => none
  | .marker => some .success
  | .base => fixed (CScanBase.operandWidth (header.toNat / 16).toUInt8 (tail[0]?.getD 0)
      (tail[1]?.getD 0) (tail[4]?.getD 0)).toNat tail
  | .loop => do
    let count :: size :: bytes := tail | none
    let (body, rest) ← span size.toNat bytes
    return .loop count body rest
  | .policy fmt => do
    let kind :: args := tail | none
    CPolicyFrame.framed fmt.toNat kind args

private theorem policy_action (header kind : UInt8) (args : Bytes)
    (pol : header.toNat / 16 = 11) :
    fromAction header (kind :: args) = frame header (kind :: args) := by
  have normal : header ≠ 0xcf := by intro h; subst header; contradiction
  rw [CPolicyFrame.instruction_eq header kind args pol]
  by_cases zero : header ≠ 0xb0 ∧ CPolicyFrame.requiresZero kind = true <;>
    simp [fromAction, classify, UInt8.toNat_div, pol, normal, zero]

theorem fromAction_eq (header : UInt8) (tail : Bytes) :
    fromAction header tail = frame header tail := by
  by_cases marker : header = 0xcf
  · subst header; rfl
  by_cases policy : header.toNat / 16 = 11
  · cases tail with
    | nil => simp [fromAction, classify, UInt8.toNat_div, frame, policy, marker, policyFrame]
    | cons kind args => exact policy_action header kind args policy
  rw [← decodeFrame_eq]
  have bounded := header.toNat_lt
  have families : header.toNat / 16 = 0 ∨ header.toNat / 16 = 1 ∨ header.toNat / 16 = 2 ∨
      header.toNat / 16 = 3 ∨ header.toNat / 16 = 4 ∨ header.toNat / 16 = 5 ∨
      header.toNat / 16 = 6 ∨ header.toNat / 16 = 7 ∨ header.toNat / 16 = 8 ∨
      header.toNat / 16 = 9 ∨ header.toNat / 16 = 10 ∨ header.toNat / 16 = 12 ∨
      header.toNat / 16 = 13 ∨ header.toNat / 16 = 14 ∨ header.toNat / 16 = 15 := by omega
  rcases families with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    simp [fromAction, classify, UInt8.toNat_div, decodeFrame, marker, h] <;> try rfl
  by_cases proper : header = 0x50 <;> simp [proper]
  cases tail with
  | nil => rfl
  | cons a rest => cases rest <;> rfl

end RegScript.Wire.CHeader
