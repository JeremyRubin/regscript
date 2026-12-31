import Zstd.Paged.LiteralSelect
import Zstd.Paged.LiteralDebit
import Zstd.Paged.LiteralGroup
import Zstd.Huffman.EmitChunk

/-! The complete symbol group. Even when the group's budget
    check fails, every store lies inside the reserved output span. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Emit (CodeTable OutputSpan Appended BitSlot)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

def GroupKept (u v : Registers) :=
  ∀ i, i ∉ [5,6,7,10,14,15,16,17,28,29,30] → v i = u i

def RunResult (domain : Nat → Prop) (u : Registers) (m : RAM) (s : Cpu)
    (old : ByteArray) (left n : Nat) (out : Option (Nat × ByteArray)) : Prop :=
  match out with
  | none => ∃ k v a, GroupKept u v ∧
      (∀ i, (i < u 10 ∨ u 10+n ≤ i) → (i < u 13+24 ∨ u 13+28 ≤ i) → a i = m i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+347) v a
  | some (next,output) => ∃ k v a, GroupKept u v ∧
      v 15 = next ∧ v 10 = u 10+n ∧ v 14 = u 14-n ∧
      next ≤ left ∧ readLE a 4 (u 13+24) = next ∧ Appended old output a (u 10) n ∧
      (∀ i, (i < u 10 ∨ u 10+n ≤ i) → (i < u 13+24 ∨ u 13+28 ≤ i) → a i = m i) ∧
      Link.AtPC Verifier.text domain s k (if n < u 14 then ZstdPC.emit+112 else ZstdPC.emit+184) v a

theorem chunkRun (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+150) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (span : OutputSpan domain (u 18) work (u 10) (min 5 (u 14)))
    {p : Nat} (src : u 13 = p)
    (slot : BitSlot domain m p (u 10) (min 5 (u 14)) left)
    (live : 0 < u 14) (small : u 14 < 2^31) (bits : u 24 = 64) (offset : u 25 = 4096)
    (loaded : rv.left (u 5) (rv.mask (rv.subWord 0 (u 15)) 7 % 64) = Block.window input left 0) :
    RunResult domain u m s old left (min 5 (u 14))
      (Zstd.scalar lookup log input left old (min 5 (u 14))) := by
  obtain ⟨k,r,word,size,zero,limit,keep,entry⟩ := selectGroup hit rfl live small span.fits loaded
  have rows : CodeTable domain m (r 18) work lookup log := by rw [keep 18 (by decide)]; exact table
  have dest : OutputSpan domain (r 18) work (r 10) (min 5 (u 14)) := by
    rw [keep 18 (by decide),keep 10 (by decide)]
    exact span
  obtain ⟨j,v,a,out,target,_,same,outside,bytes,decoded,check⟩ :=
    group old entry rows dest (by omega) (by omega) (by rw [keep 10 (by decide)]; exact limit)
      word zero ((keep 24 (by decide)).trans bits) ((keep 25 (by decide)).trans offset)
  rw [keep 10 (by decide)] at target outside bytes
  have stable : GroupKept u v := by
    intro i hi
    simp at hi
    exact (same i (by simp [hi])).trans (keep i (by simp [hi]))
  have ptr := stable 13 (by decide)
  have := slot.apart
  have := slot.fits
  have value : readLE a 4 (v 13+24) = left := by
    rw [ptr,src]
    exact (read_same _ _ fun i lo hi => outside i (by omega)).trans slot.value
  have run := debit check (by omega) (by rw [ptr,src]; exact slot.slot)
    value slot.small ((same 14 (by decide)).trans (keep 14 (by decide)))
    ((same 16 (by decide)).trans size) small
  rw [decoded]
  split at run <;> rename_i test
  · rw [if_neg (by omega)]
    refine ⟨_,_,_,?_,fun i hi _ => outside i hi,run⟩
    intro i hi
    have ne : i ≠ 15 := by simp at hi; omega
    rw [put,if_neg ne,stable i hi]
  rw [if_pos (by omega)]
  obtain ⟨w,debit',remain,kept,back⟩ := run
  simp only [ptr,show 5 < u 14 ↔ min 5 (u 14) < u 14 by omega] at back
  have := slot.small
  refine ⟨_,_,_,?_,debit',?_,remain,by omega,read_store _ _ _ _ (by omega),?_,?_,back⟩
  · intro i hi
    exact (kept i (by simp at hi; simp [hi])).trans (stable i hi)
  · exact (kept 10 (by decide)).trans target
  · exact bytes.same (fun i lo => store_outside _ _ _ _ _ (by omega))
  exact fun i lo hi => (store_outside _ _ _ _ _ (by omega)).trans (outside i lo)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
