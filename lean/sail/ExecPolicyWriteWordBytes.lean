import SourceBorrow
import RegScript.RV.Verifier.OperandReader
import RegScript.ReleaseWords

/-! Recover the little-endian octets from the two groups of byte stores.
  The other half of this frame holds the return address. -/
namespace RegScript.RV64.SailProof.PolicyOp.WriteWord

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v : Registers} {m : RAM} {n p k skip : Nat}

def base (v : Registers) := v 2-16
def spill (v : Registers) (m : RAM) := storeLE m 8 (base v+8) (v 1)

/-- The linked writers issue one byte store per shift, low byte first. -/
def storeBytes (m : RAM) (p n : Nat) : Nat → RAM
  | 0 => m
  | i+1 => storeLE (storeBytes m p n i) 1 (p + i) ((n >>> (8 * i)) % 256)

theorem storeBytes.keep (away : k < p ∨ p+skip ≤ k) : storeBytes m p n skip k = m k := by
  induction skip with
  | zero => rfl
  | succ i ih => rw [storeBytes, store_outside _ _ _ _ _ (by omega), ih (by omega)]

theorem storeBytes.read (inside : k < skip) :
    readLE (storeBytes m p n skip) 1 (p+k) = (n >>> (8 * k)) % 256 := by
  induction skip with
  | zero => contradiction
  | succ i ih =>
    rw [storeBytes]
    by_cases last : k = i
    · subst k
      exact read_store _ 1 _ _ (Nat.mod_lt _ (by decide : 0 < 256))
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact ih (by omega)

theorem storeBytes.value (top : p+8 < 2^64) (mapped : Mapped domain 8 p) :
    SourceOp.Borrow domain (storeBytes m p n 8) p (ReleaseWords.word n) := by
  have size : (ReleaseWords.word n).length = 8 := by simp [ReleaseWords.word]
  refine ⟨by omega, fun i lo hi => mapped i lo (by omega), ?_⟩
  intro i b found
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [size] at bound
  rw [ReleaseWords.word, VM.bigEndian, ← List.map_reverse, List.reverse_reverse,
    List.getElem?_map, List.getElem?_eq_getElem (by simpa using bound), List.getElem_range] at found
  cases found
  exact storeBytes.read bound

def saved (v : Registers) (m : RAM) (n : Nat) :=
  storeBytes (spill v m) (base v) n 8

theorem saved.keep (room : 16 ≤ v 2) (away : k < base v ∨ v 2 ≤ k) :
    saved v m n k = m k := by
  have : base v+16 = v 2 := Nat.sub_add_cancel room
  rw [saved, storeBytes.keep (by omega)]
  exact store_outside _ _ _ _ _ (by omega)

theorem saved.link (fits : v 1 < 2^64) :
    readLE (saved v m n) 8 (base v+8) = v 1 :=
  (read_same _ _ (fun _ lo _ => storeBytes.keep (Or.inr lo))).trans (read_store _ _ _ _ fits)

theorem saved.value (room : 16 ≤ v 2) (top : v 2 < 2^64)
    (mapped : Mapped domain 16 (base v)) :
    SourceOp.Borrow domain (saved v m n) (base v) (ReleaseWords.word n) := by
  have span : base v+16 = v 2 := Nat.sub_add_cancel room
  exact storeBytes.value (by omega) (fun _ lo hi => mapped _ lo (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.WriteWord
