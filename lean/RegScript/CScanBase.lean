import RegScript.Wire

namespace RegScript.Wire.CScanBase

inductive Atom where
  | read | hash | slice | joinBits | join | path | digits | sumAbs | equal | sighash | chain

def Atom.family : Atom → Nat
  | .read => 0 | .hash => 1 | .slice => 3 | .joinBits => 4 | .join => 6 | .path => 7
  | .digits => 9 | .sumAbs => 10 | .equal => 12 | .sighash => 13 | .chain => 14

@[export regscript_base_operand_width]
def operandWidth (family a b e : UInt8) : UInt16 :=
  match family with
  | 0 | 13 => 1
  | 1 => 2 + b.toUInt16
  | 3 | 4 | 9 => 4
  | 6 => 1 + a.toUInt16
  | 7 => 5
  | 10 => 3
  | 12 => if a == 255 then 2 + b.toUInt16 else 1
  | 14 => 5 + e.toUInt16
  | _ => 65535

private def consumed : Option Frame → Option Nat
  | some (.op a _) => some a.length
  | _ => none

private theorem fixed_eq (n : Nat) (tail : Bytes) : consumed (fixed n tail) =
    if n ≤ tail.length then some n else none := by
  by_cases h : n ≤ tail.length
  · simp [consumed, fixed, span, Nat.min_eq_left h, h]
  · have ne : tail.length ≠ n := by omega
    simp [consumed, fixed, span, Nat.min_eq_right (Nat.le_of_not_ge h), h, ne]

private theorem vector_eq (p : Nat) (tail : Bytes) :
    consumed (vector p tail) =
      let n := p + 1 + (tail[p]?.getD 0).toNat
      if n ≤ tail.length then some n else none := by
  unfold vector
  cases h : tail[p]? with
  | none =>
    have t := List.getElem?_eq_none_iff.mp h
    simp [consumed, show ¬p + 1 ≤ tail.length by omega]
  | some v => simp [fixed_eq]

private theorem equal_eq (header : UInt8) (f : header.toNat / 16 = 12) (normal : header ≠ 0xcf)
    (tail : Bytes) : consumed (Wire.frame header tail) =
      let a := tail[0]?.getD 0
      let n := if a == 255 then 2 + (tail[1]?.getD 0).toNat else 1
      if n ≤ tail.length then some n else none := by
  cases tail with
  | nil => simp [Wire.frame, f, normal, consumed]
  | cons a tail =>
    by_cases ff : a = 255 <;> cases tail <;>
      simp [Wire.frame, f, normal, ff, fixed_eq] <;> rfl

theorem width_correct (op : Atom) (header : UInt8) (tail : Bytes)
    (family : header.toNat / 16 = op.family) (normal : header ≠ 0xcf) :
    consumed (Wire.frame header tail) =
      let n := (operandWidth op.family.toUInt8 (tail[0]?.getD 0) (tail[1]?.getD 0)
        (tail[4]?.getD 0)).toNat
      if n ≤ tail.length then some n else none := by
  have small (a : UInt8) (k : Nat) (h : k ≤ 5) : (k + a.toNat) % 2^16 = k + a.toNat := by
    have := a.toNat_lt
    apply Nat.mod_eq_of_lt; omega
  cases op <;> simp only [Atom.family] at family ⊢
  all_goals first
    | rw [equal_eq header family normal]
    | simp only [Wire.frame, family]
  all_goals simp [operandWidth, vector_eq, fixed_eq, UInt16.toNat_add, small]
  all_goals split <;> simp_all [UInt16.toNat_add]
  all_goals have := (tail[1]?.getD 0).toNat_lt
  all_goals simp [Nat.mod_eq_of_lt (show 2 + (tail[1]?.getD 0).toNat < 65536 by omega)]

end RegScript.Wire.CScanBase
