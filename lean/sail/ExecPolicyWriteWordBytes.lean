import SourceBorrow
import RegScript.RV.Verifier.OperandReader
import RegScript.ReleaseWords

/-! Recover the big-endian octets from the two groups of byte stores.
  The other half of this frame holds the return address. -/
namespace RegScript.RV64.SailProof.PolicyOp.WriteWord

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v : Registers} {m : RAM} {n p k skip : Nat}

def base (v : Registers) := v 2-16
def spill (v : Registers) (m : RAM) := storeLE m 8 (base v+8) (v 1)

def chunk (m : RAM) (p n skip : Nat) :=
  let m := storeLE m 1 p ((n >>> (skip+24)) % 256)
  let m := storeLE m 1 (p+1) ((n >>> (skip+16)) % 256)
  let m := storeLE m 1 (p+2) ((n >>> (skip+8)) % 256)
  storeLE m 1 (p+3) ((n >>> skip) % 256)

def saved (v : Registers) (m : RAM) (n : Nat) :=
  chunk (chunk (spill v m) (base v+4) n 0) (base v) n 32

private theorem chunk.keep (away : k < p ∨ p+4 ≤ k) : chunk m p n skip k = m k := by
  unfold chunk
  iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

private theorem chunk.read (inside : k < 4) :
    readLE (chunk m p n skip) 1 (p+k) = ((n >>> (skip+8*(3-k))) % 256) := by
  unfold chunk
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    repeat' first
      | exact read_store _ 1 _ _ (Nat.mod_lt _ (by decide : 0 < 256))
      | rw [read_disjoint _ _ _ _ _ _ (by omega)]

theorem saved.keep (room : 16 ≤ v 2) (away : k < base v ∨ v 2 ≤ k) :
    saved v m n k = m k := by
  have : base v+16 = v 2 := Nat.sub_add_cancel room
  rw [saved, chunk.keep (by omega), chunk.keep (by omega)]
  exact store_outside _ _ _ _ _ (by omega)

theorem saved.link (fits : v 1 < 2^64) :
    readLE (saved v m n) 8 (base v+8) = v 1 := by
  refine (read_same _ _ ?_).trans (read_store m 8 (base v+8) (v 1) fits)
  intro i lo hi
  rw [saved, chunk.keep (by omega), chunk.keep (by omega)]
  rfl

theorem saved.value (room : 16 ≤ v 2) (top : v 2 < 2^64)
    (mapped : Mapped domain 16 (base v)) :
    SourceOp.Borrow domain (saved v m n) (base v) (ReleaseWords.word n) := by
  have span : base v+16 = v 2 := Nat.sub_add_cancel room
  have size : (ReleaseWords.word n).length = 8 := by simp [ReleaseWords.word]
  refine ⟨by omega, fun i lo hi => mapped i lo (by omega), ?_⟩
  intro i b found
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [size] at bound
  rw [ReleaseWords.word, VM.bigEndian, List.getElem?_map, List.getElem?_eq_getElem
    (by simp; exact bound), List.getElem_reverse, List.getElem_range] at found
  cases found
  rw [List.length_range, saved]
  change _ = (n >>> (8*(8-1 - i))) % 256
  by_cases high : i < 4
  · rw [chunk.read high]
    rw [show 32+8*(3 - i) = 8*(8-1 - i) by omega]
  have small : i-4 < 4 := by omega
  refine (read_same _ _ (fun k lo hi => chunk.keep (by omega))).trans ?_
  rw [show base v + i = base v+4+(i-4) by omega, chunk.read small,
    show 0+8*(3-(i-4)) = 8*(8-1 - i) by omega]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.WriteWord
