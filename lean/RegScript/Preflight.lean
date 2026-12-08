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

end RegScript.Wire
