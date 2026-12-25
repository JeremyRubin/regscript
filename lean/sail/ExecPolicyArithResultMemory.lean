import ExecPolicyArithResultStores
import ExecPolicyWriteWordBytes

/-! The arithmetic arms emit the low half first and the predicate
  arms emit the high half first. Both orders give the same big-endian
  span, confined to eight bytes of the policy stack. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel addr : Nat} {kind : UInt8} {x y : UInt64}

open WriteWord (chunk)

def output (v : Registers) (m : RAM) (n : Nat) (highFirst : Bool) :=
  if highFirst then chunk (chunk m (base v+16) n 32) (base v+20) n 0
  else chunk (chunk m (base v+20) n 0) (base v+16) n 32

variable {p n k skip : Nat} {highFirst : Bool}

private theorem untouched (away : k < p ∨ p+4 ≤ k) : chunk m p n skip k = m k := by
  unfold chunk
  iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

private theorem digit (inside : k < 4) :
    readLE (chunk m p n skip) 1 (p+k) = ((n >>> (skip+8*(3-k))) % 256) := by
  unfold chunk
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    repeat' first
      | exact read_store _ 1 _ _ (Nat.mod_lt _ (by decide : 0 < 256))
      | rw [read_disjoint _ _ _ _ _ _ (by omega)]

theorem output.keep (away : k < base v+16 ∨ base v+24 ≤ k) : output v m n highFirst k = m k := by
  unfold output
  split <;> rw [untouched (by omega), untouched (by omega)]

theorem output.value (stack : Stack domain v pc) :
    SourceOp.Borrow domain (output v m n highFirst) (base v+16) (ReleaseWords.word n) := by
  have := stack.top
  have := stack.fits 2
  have size : (ReleaseWords.word n).length = 8 := by simp [ReleaseWords.word]
  refine ⟨by omega, fun i lo hi => stack.mapped i (by omega) (by omega), ?_⟩
  intro i b found
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [size] at bound
  rw [ReleaseWords.word, VM.bigEndian, List.getElem?_map, List.getElem?_eq_getElem
    (by simp; exact bound), List.getElem_reverse, List.getElem_range] at found
  cases found
  rw [List.length_range]
  change _ = (n >>> (8*(8-1 - i))) % 256
  unfold output
  by_cases high : i < 4
  · rw [show 8*(8-1 - i) = 32+8*(3 - i) by omega]
    split
    · exact (read_same _ _ (fun k lo hi => untouched (by omega))).trans (digit high)
    exact digit high
  have small : i-4 < 4 := by omega
  rw [show base v+16 + i = base v+20+(i-4) by omega, show 8*(8-1 - i) = 0+8*(3-(i-4)) by omega]
  split
  · exact digit small
  exact (read_same _ _ (fun k lo hi => untouched (by omega))).trans (digit small)

theorem output.word_mod (n : Nat) : ReleaseWords.word (n%2^64) = ReleaseWords.word n := by
  simpa [ReleaseWords.word, VM.unsigned_bigEndian_mod] using VM.bigEndian_unsigned (VM.bigEndian n 8)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
