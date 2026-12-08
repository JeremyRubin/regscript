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

private theorem format_range (kind : UInt8) :
    (CPolicyFrame.format kind).toNat ≤ 8 ∧
    ((CPolicyFrame.format kind).toNat = 7 ↔ kind = 0x1b) := by
  have all : ∀ i : Fin 256, (CPolicyFrame.format i.val.toUInt8).toNat ≤ 8 ∧
      ((CPolicyFrame.format i.val.toUInt8).toNat = 7 ↔ i.val.toUInt8 = 0x1b) := by decide +kernel
  simpa using all ⟨kind.toNat, kind.toNat_lt⟩

private theorem ordinary_format {kind : UInt8} {tail args rest : Bytes}
    (h : CPolicyFrame.framed (CPolicyFrame.format kind).toNat kind tail = some (.op args rest)) :
    (CPolicyFrame.format kind).toNat ≠ 5 ∧ (CPolicyFrame.format kind).toNat ≠ 8 := by
  constructor
  · intro fmt
    rw [fmt] at h
    cases tail with
    | nil => contradiction
    | cons cond sizes => simp [CPolicyFrame.framed, Option.bind_eq_some_iff] at h
  · intro fmt; simp [fmt, CPolicyFrame.framed] at h

/-- Every successfully framed ordinary opcode is in the execution routing
check. Its tag selects base, policy or the dedicated SIGSITE handler. -/
theorem action_of_op (header : UInt8) (tail args rest : Bytes)
    (h : frame header tail = some (.op args rest)) :
    let tag := (action header (tail.headD 0) (!tail.isEmpty)).toNat
    (tag = 2 ∧ header.toNat / 16 ≠ 11) ∨
      (4 ≤ tag ∧ tag ≤ 11 ∧ tag ≠ 9 ∧ header.toNat / 16 = 11 ∧
        (tag = 11 ↔ tail.head? = some 0x1b)) := by
  rw [← fromAction_eq] at h
  unfold fromAction at h
  simp only [action]
  cases sel : classify header (tail.headD 0) (!tail.isEmpty) <;> rw [sel] at h
  case invalid => contradiction
  case marker => cases h
  case loop =>
    cases tail with
    | nil => contradiction
    | cons count more =>
      cases more with
      | nil => contradiction
      | cons size bytes => simp [Option.bind_eq_some_iff] at h
  case base =>
    left
    refine ⟨rfl, ?_⟩
    intro isPolicy
    unfold classify at sel
    simp [UInt8.toNat_div, isPolicy] at sel
    repeat' split at sel
    all_goals contradiction
  case policy fmt =>
    cases tail with
    | nil => contradiction
    | cons kind raw =>
      have classification : header.toNat / 16 = 11 ∧ fmt = CPolicyFrame.format kind := by
        unfold classify at sel
        simp only [List.headD_cons, List.isEmpty_cons, Bool.not_false, UInt8.toNat_div, UInt8.reduceToNat] at sel
        repeat' split at sel
        all_goals simp_all <;> split at sel <;> simp_all
      obtain ⟨family, rfl⟩ := classification
      have ⟨noIf, noMarker⟩ := ordinary_format h
      have ⟨bound, sigsite⟩ := format_range kind
      right
      simp only [UInt16.toNat_add, UInt8.toNat_toUInt16, UInt16.reduceToNat, List.head?_cons,
        Option.some.injEq]
      rw [← sigsite, family]
      omega

end RegScript.Wire.CHeader
