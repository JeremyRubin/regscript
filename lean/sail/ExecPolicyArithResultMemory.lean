import ExecPolicyArithResultStores
import ExecPolicyWriteWordBytes

/-! The arithmetic arms emit the low half first and the predicate
  arms emit the high half first. Both orders give the same big-endian
  span at offset 16 in both arithmetic and packed product frames. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {m : RAM} {sp : Nat}

open WriteWord (chunk)

def output (sp : Nat) (m : RAM) (n : Nat) (highFirst : Bool) :=
  if highFirst then chunk (chunk m (sp+16) n 32) (sp+20) n 0
  else chunk (chunk m (sp+20) n 0) (sp+16) n 32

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

theorem output.keep (away : k < sp+16 ∨ sp+24 ≤ k) : output sp m n highFirst k = m k := by
  unfold output
  split <;> rw [untouched (by omega), untouched (by omega)]

theorem output.value (room : sp+24 < 2^64) (mapped : Mapped domain 8 (sp+16)) :
    SourceOp.Borrow domain (output sp m n highFirst) (sp+16) (ReleaseWords.word n) := by
  have size : (ReleaseWords.word n).length = 8 := by simp [ReleaseWords.word]
  refine ⟨by omega, fun i lo hi => mapped i (by omega) (by omega), ?_⟩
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
  rw [show sp+16 + i = sp+20+(i-4) by omega, show 8*(8-1 - i) = 0+8*(3-(i-4)) by omega]
  split
  · exact digit small
  exact (read_same _ _ (fun k lo hi => untouched (by omega))).trans (digit small)

theorem emit.reaches {next : Trace} {endAt : Link.Exit} (room : sp+24 < 2^64)
    (done : Link.Reaches domain next (output sp m n false) endAt) :
    Link.Reaches domain (emit rv sp n next) m endAt := by
  have offset (i : Nat) (small : i ≤ 23) : rv.plus sp i = sp + i := Nat.mod_eq_of_lt (by omega)
  unfold emit
  rw [offset 16 (by decide), offset 17 (by decide), offset 18 (by decide), offset 19 (by decide),
    offset 20 (by decide), offset 21 (by decide), offset 22 (by decide), offset 23 (by decide)]
  iterate 8 refine Link.Reaches.store rfl ?_
  exact done

theorem output.word_mod (n : Nat) : ReleaseWords.word (n%2^64) = ReleaseWords.word n := by
  simpa [ReleaseWords.word, VM.unsigned_bigEndian_mod] using VM.bigEndian_unsigned (VM.bigEndian n 8)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
