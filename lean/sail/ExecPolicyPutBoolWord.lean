import SourceBorrow
import RegScript.RV.Verifier.OperandReader
import RegScript.ReleaseWords

/-! Relate the seven explicit zero stores and final predicate byte
  to the release model's big-endian word. -/
namespace RegScript.RV64.SailProof.PolicyOp.PutBool

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v : Registers} {m : RAM} {k : Nat} {bit : Bool}

def base (v : Registers) := v 2-32
def spill (v : Registers) (m : RAM) := storeLE m 8 (base v+24) (v 1)

private def pad (m : RAM) (p : Nat) : Nat → RAM
  | 0 => m
  | n+1 => storeLE (pad m p n) 1 (p+n) 0

def saved (v : Registers) (m : RAM) (bit : Bool) :=
  storeLE (pad (spill v m) (base v+16) 7) 1 (base v+23) bit.toNat

private theorem pad.keep {p n : Nat} (away : k < p ∨ p+n ≤ k) :
    pad m p n k = m k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad, store_outside _ _ _ _ _ (by omega), ih (by omega)]

private theorem pad.read {p n : Nat} (inside : k < n) :
    readLE (pad m p n) 1 (p+k) = 0 := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [pad]
    by_cases last : k = n
    · rw [last]
      exact read_store _ _ _ _ (by decide)
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact ih (by omega)

theorem saved.keep (room : 32 ≤ v 2) (away : k < base v+16 ∨ v 2 ≤ k) :
    saved v m bit k = m k := by
  have top : base v+32 = v 2 := Nat.sub_add_cancel room
  rw [saved, store_outside _ _ _ _ _ (by omega), pad.keep (by omega)]
  exact store_outside _ _ _ _ _ (by omega)

theorem saved.link (fits : v 1 < 2^64) :
    readLE (saved v m bit) 8 (base v+24) = v 1 := by
  rw [saved, read_disjoint _ _ _ _ _ _ (by omega)]
  exact (read_same _ _ (fun k lo hi => pad.keep (by omega))).trans (read_store _ _ _ _ fits)

theorem saved.value (room : 32 ≤ v 2) (top : v 2 < 2^64)
    (mapped : Mapped domain 32 (base v)) :
    SourceOp.Borrow domain (saved v m bit) (base v+16) (ReleaseWords.predicate bit) := by
  have span : base v+32 = v 2 := Nat.sub_add_cancel room
  have word : ReleaseWords.predicate bit =
      List.replicate 7 0 ++ [bit.toNat.toUInt8] := by cases bit <;> rfl
  rw [word]
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro i lo hi
    simp at hi
    exact mapped i (by omega) (by omega)
  intro i b found
  by_cases zero : i < 7
  · rw [List.getElem?_append_left (by simp [zero]), List.getElem?_eq_getElem
      (by simp [zero]), List.getElem_replicate] at found
    cases found
    rw [saved, read_disjoint _ _ _ _ _ _ (by omega)]
    exact pad.read zero
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  simp at bound
  have eq : i = 7 := by omega
  subst i
  cases found
  have low : bit.toNat < 256 := by cases bit <;> decide
  rw [saved, read_store _ _ _ _ low]
  cases bit <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.PutBool
