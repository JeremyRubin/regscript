import RegScript.Nano.Base
import RegScript.Model

namespace RegScript.NanoBase

private def left (i : Fin 8) : Fin 16 := ⟨i, by omega⟩
private def right (i : Fin 8) : Fin 16 := ⟨8+i.val, by omega⟩

private def compareBits : List (Fin 8) → Body 16
  | [] => .skip
  | i :: rest =>
    let next := compareBits rest
    .seq (.branch (left i) (.branch (right i) .skip .reject)
      (.branch (right i) .reject .skip)) next

private theorem accepts (bits : List (Fin 8)) (s : Frame 16) :
    run (compareBits bits) s =
      if bits.all (fun i => s (left i) == s (right i)) then some s else none := by
  induction bits with
  | nil => rfl
  | cons i rest ih =>
    cases a : s (left i) <;> cases b : s (right i) <;> simp [compareBits, run, a, b, ih]

private def pair (a b : UInt8) : Frame 16 := fun r =>
  if r.val < 8 then a.toBitVec.getLsbD r.val else b.toBitVec.getLsbD (r.val-8)

def byteEq (a b : UInt8) : Bool :=
  (run (compareBits (List.finRange 8)) (pair a b)).isSome

theorem byteEq_eq (a b : UInt8) : byteEq a b = (a == b) := by
  unfold byteEq
  rw [accepts]
  by_cases same : a = b
  · subst b
    simp [pair, left, right, show ∀ i : Fin 8, ¬8+i.val < 8 by omega]
  · have diff : ¬∀ i : Fin 8, a.toBitVec.getLsbD i.val = b.toBitVec.getLsbD i.val := by
      intro h
      apply same
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      exact h ⟨i, hi⟩
    simp at diff
    simp [left, right, pair, show ∀ i : Fin 8, ¬8+i.val < 8 by omega, diff, beq_eq_false_iff_ne.mpr same]

def bytesEq : Bytes → Bytes → Bool
  | [], [] => true
  | a::as, b::bs => byteEq a b && bytesEq as bs
  | _, _ => false

theorem bytesEq_eq : bytesEq = (fun a b : Bytes => a == b) := by
  funext as bs
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp [bytesEq, byteEq_eq, ih, List.cons_beq_cons]

end RegScript.NanoBase
