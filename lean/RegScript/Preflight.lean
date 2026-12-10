import RegScript.CPolicyFrame
import RegScript.CScanBase

namespace RegScript.Wire

private def ordinaryFrame (op : CScanBase.Atom) (tail : Bytes) : Option Frame :=
  let width := CScanBase.operandWidth op.family.toUInt8 (tail[0]?.getD 0)
    (tail[1]?.getD 0) (tail[4]?.getD 0)
  fixed width.toNat tail

/-- Decode the next bounded wire range using the base width and policy format
tables. Ordinary frames retain exactly the operand prefix for execution. -/
def decodeFrame (header : UInt8) (tail : Bytes) : Option Frame :=
  if header = 0xcf then some .success else
  match header.toNat / 16 with
  | 0 => ordinaryFrame .read tail
  | 1 => ordinaryFrame .hash tail
  | 2 | 8 | 15 => some .success
  | 3 => ordinaryFrame .slice tail
  | 4 => ordinaryFrame .joinBits tail
  | 5 => do
    if header != 0x50 then return .success
    let count :: size :: bytes := tail | none
    let (body, rest) ← span size.toNat bytes
    return .loop count body rest
  | 6 => ordinaryFrame .join tail
  | 7 => ordinaryFrame .path tail
  | 9 => ordinaryFrame .digits tail
  | 10 => ordinaryFrame .sumAbs tail
  | 11 => do
    let kind :: args := tail | none
    if header != 0xb0 && CPolicyFrame.requiresZero kind then return .success
    CPolicyFrame.framed (CPolicyFrame.format kind).toNat kind args
  | 12 => ordinaryFrame .equal tail
  | 13 => ordinaryFrame .sighash tail
  | 14 => ordinaryFrame .chain tail
  | _ => none

private theorem refit_fixed (n : Nat) (bytes : Bytes) :
    (CScanBase.consumed (fixed n bytes)).bind (fixed · bytes) = fixed n bytes := by
  rw [CPolicyFrame.fixed_prefix]
  by_cases h : n ≤ bytes.length <;> simp [h, CScanBase.consumed, Nat.min_eq_left,
    CPolicyFrame.fixed_prefix]

private theorem refit_vector (n : Nat) (bytes : Bytes) :
    (CScanBase.consumed (vector n bytes)).bind (fixed · bytes) = vector n bytes := by
  unfold vector
  cases bytes[n]? <;> first | rfl | apply refit_fixed

private theorem ordinaryFrame_eq (op : CScanBase.Atom) (header : UInt8) (tail : Bytes)
    (family : header.toNat / 16 = op.family) (normal : header ≠ 0xcf) :
    ordinaryFrame op tail = frame header tail := by
  let n := (CScanBase.operandWidth op.family.toUInt8 (tail[0]?.getD 0)
    (tail[1]?.getD 0) (tail[4]?.getD 0)).toNat
  have width : CScanBase.consumed (frame header tail) = if n ≤ tail.length then some n else none := by
    exact CScanBase.width_correct op header tail family normal
  have refit : (CScanBase.consumed (frame header tail)).bind (fixed · tail) = frame header tail := by
    cases op <;> simp only [CScanBase.Atom.family] at family
    all_goals simp only [frame, family]
    all_goals first | apply refit_fixed | apply refit_vector | skip
    simp only [normal, ↓reduceIte]
    cases tail with
    | nil => rfl
    | cons rhs more =>
      simp only
      split <;> first | apply refit_fixed | skip
      cases more <;> first | rfl | apply refit_fixed
  rw [← refit, width]
  change fixed n tail = _
  by_cases h : n ≤ tail.length <;> simp [h, CPolicyFrame.fixed_prefix]

theorem decodeFrame_eq (header : UInt8) (tail : Bytes) : decodeFrame header tail = frame header tail := by
  unfold decodeFrame
  split
  · rename_i h
    subst header
    rfl
  · rename_i normal
    split <;> first
      | apply ordinaryFrame_eq <;> assumption
      | (rename_i family; simp [frame, family])
      | skip
    · rfl
    · cases tail with
      | nil => rfl
      | cons kind args => simp [CPolicyFrame.frame_eq]

inductive PreflightResult where
  | malformed | marker | complete
  deriving DecidableEq, Repr

def PreflightResult.ofScan : ScanResult → PreflightResult
  | .malformed => .malformed
  | .success => .marker
  | .program _ => .complete

def PreflightResult.continueWith : PreflightResult → PreflightResult → PreflightResult
  | .malformed, _ => .malformed
  | .marker, _ => .marker
  | .complete, next => next

private structure Range where
  fuel : Nat
  ifDepth : Nat
  loopDepth : Nat
  wire : Bytes

-- A branch replaces one range by at most three ranges with smaller fuel.
private def weight : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * (weight n + 1)

private def rank : List Range → Nat
  | [] => 0
  | r :: rs => weight r.fuel + 1 + rank rs

/-- Visit pending bounded ranges in wire order. IF schedules both arms and
REPEAT schedules its body once, regardless of its last ordinal. -/
private def visit : List Range → PreflightResult
  | [] => .complete
  | ⟨_, _, _, []⟩ :: pending => visit pending
  | ⟨0, _, _, _ :: _⟩ :: _ => .malformed
  | ⟨n + 1, i, d, header :: tail⟩ :: pending =>
    match decodeFrame header tail with
    | none => .malformed
    | some .success => .marker
    | some (.op _ rest) => visit (⟨n, i, d, rest⟩ :: pending)
    | some (.loop _ body rest) =>
      if d ≥ 4 then .malformed else
      visit (⟨n, i, d+1, body⟩ :: ⟨n, i, d, rest⟩ :: pending)
    | some (.branch _ _ yes no rest) =>
      if i ≥ 32 then .malformed else
      visit (⟨n, i+1, d, yes⟩ :: ⟨n, i+1, d, no⟩ :: ⟨n, i, d, rest⟩ :: pending)
termination_by ranges => rank ranges
decreasing_by all_goals simp [rank, weight] <;> omega

def preflightRange (fuel ifDepth loopDepth : Nat) (wire : Bytes) : PreflightResult :=
  visit [⟨fuel, ifDepth, loopDepth, wire⟩]

def preflight (wire : Bytes) : PreflightResult := preflightRange wire.length 0 0 wire

private theorem visit_eq (fuel offset i d : Nat) (wire : Bytes) (rev : List Instr)
    (pending : List Range) :
    visit (⟨fuel, i, d, wire⟩ :: pending) =
      (PreflightResult.ofScan (scanRange fuel offset i d wire rev)).continueWith (visit pending) := by
  induction fuel generalizing offset i d wire rev pending with
  | zero => cases wire <;> rw [visit, scanRange] <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rw [visit, scanRange]; rfl
    | cons header tail =>
      rw [visit, decodeFrame_eq, scanRange]
      cases f : frame header tail with
      | none => rfl
      | some fr =>
        cases fr with
        | success => rfl
        | op args rest => exact ih _ _ _ _ _ _
        | loop count body rest =>
          by_cases limit : d ≥ 4
          · simp only [limit, ↓reduceIte]; rfl
          · simp only [limit, ↓reduceIte]
            rw [ih (offset + 3) i (d + 1) body []]
            cases scanRange fuel (offset + 3) i (d + 1) body [] with
            | malformed | success => rfl
            | program code => exact ih _ _ _ _ _ _
        | branch cond size yes no rest =>
          by_cases limit : i ≥ 32
          · simp only [limit, ↓reduceIte]; rfl
          · simp only [limit, ↓reduceIte]
            rw [ih (offset + size) (i + 1) d yes []]
            cases scanRange fuel (offset + size) (i + 1) d yes [] with
            | malformed | success => rfl
            | program yesCode =>
              simp only [PreflightResult.ofScan, PreflightResult.continueWith]
              rw [ih (offset + size + yes.length) (i + 1) d no []]
              cases scanRange fuel (offset + size + yes.length) (i + 1) d no [] with
              | malformed | success => rfl
              | program noCode => exact ih _ _ _ _ _ _

theorem preflightRange_eq (fuel offset ifDepth loopDepth : Nat) (wire : Bytes) (rev : List Instr) :
    preflightRange fuel ifDepth loopDepth wire =
      PreflightResult.ofScan (scanRange fuel offset ifDepth loopDepth wire rev) := by
  unfold preflightRange
  rw [visit_eq fuel offset ifDepth loopDepth wire rev []]
  cases scanRange fuel offset ifDepth loopDepth wire rev <;> simp [PreflightResult.ofScan,
    PreflightResult.continueWith, visit]

theorem preflight_eq (wire : Bytes) : preflight wire = PreflightResult.ofScan (scan wire) :=
  preflightRange_eq wire.length 0 0 0 wire []

end RegScript.Wire
