import Zstd.Huffman.InlineSelect
import Zstd.Huffman.InlineDebit
import Zstd.Huffman.InlineGroup
import Zstd.Huffman.EmitChunk

/-! The complete symbol group. Even when the group's budget
    check fails, every store lies inside the reserved output span. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

def GroupKept (u v : Registers) :=
  ∀ i, i ∉ [5,6,7,11,14,16,17,28,29,30,31] → v i = u i

def RunResult (domain : Nat → Prop) (u : Registers) (m : RAM) (s : Cpu)
    (old : ByteArray) (left n : Nat) (out : Option (Nat × ByteArray)) : Prop :=
  match out with
  | none => ∃ k v a, GroupKept u v ∧
      (∀ i, (i < u 11 ∨ u 11+n ≤ i) → (i < u 13+8 ∨ u 13+12 ≤ i) → a i = m i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+502) v a
  | some (next,output) => ∃ k v a, GroupKept u v ∧
      v 16 = next ∧ v 11 = u 11+n ∧ v 14 = u 14-n ∧
      next ≤ left ∧ readLE a 4 (u 13+8) = next ∧ Appended old output a (u 11) n ∧
      (∀ i, (i < u 11 ∨ u 11+n ≤ i) → (i < u 13+8 ∨ u 13+12 ≤ i) → a i = m i) ∧
      Link.AtPC Verifier.text domain s k (if n < u 14 then ZstdPC.block+1271 else ZstdPC.block+1343) v a

theorem chunkRun (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1309) u m)
    (table : CodeTable domain m (u 15) work lookup log)
    (span : OutputSpan domain (u 15) work (u 11) (min 5 (u 14)))
    {p : Nat} (src : u 13 = p+16)
    (slot : BitSlot domain m p (u 11) (min 5 (u 14)) left)
    (live : 0 < u 14) (small : u 14 < 2^31) (bits : u 25 = 64) (offset : u 20 = 4096)
    (loaded : rv.left (u 6) (rv.mask (rv.subWord 0 (u 16)) 7 % 64) = Block.window input left 0) :
    RunResult domain u m s old left (min 5 (u 14))
      (Zstd.scalar lookup log input left old (min 5 (u 14))) := by
  obtain ⟨k,r,word,size,zero,limit,keep,entry⟩ := selectGroup hit rfl live small span.fits loaded
  have rows : CodeTable domain m (r 15) work lookup log := by rw [keep 15 (by decide)]; exact table
  have dest : OutputSpan domain (r 15) work (r 11) (min 5 (u 14)) := by
    rw [keep 15 (by decide),keep 11 (by decide)]
    exact span
  obtain ⟨j,v,a,out,target,_,same,outside,bytes,decoded,check⟩ :=
    group old entry rows dest (by omega) (by omega) (by rw [keep 11 (by decide)]; exact limit)
      word zero ((keep 25 (by decide)).trans bits) ((keep 20 (by decide)).trans offset)
  rw [keep 11 (by decide)] at target outside bytes
  have stable : GroupKept u v := by
    intro i hi
    simp at hi
    exact (same i (by simp [hi])).trans (keep i (by simp [hi]))
  have ptr := stable 13 (by decide)
  have := slot.apart
  have := slot.fits
  have value : readLE a 4 (v 13+8) = left := by
    rw [ptr,src,show p+16+8 = p+24 by omega]
    exact (read_same _ _ fun i lo hi => outside i (by omega)).trans slot.value
  have run := debit check (by omega) (by rw [ptr,src,show p+16+8 = p+24 by omega]; exact slot.slot)
    value slot.small ((same 14 (by decide)).trans (keep 14 (by decide)))
    ((same 17 (by decide)).trans size) small
  rw [decoded]
  split at run <;> rename_i test
  · rw [if_neg (by omega)]
    refine ⟨_,_,_,?_,fun i hi _ => outside i hi,run⟩
    intro i hi
    have ne : i ≠ 16 := by simp at hi; omega
    rw [put,if_neg ne,stable i hi]
  rw [if_pos (by omega)]
  obtain ⟨w,debit',remain,kept,back⟩ := run
  simp only [ptr,show 5 < u 14 ↔ min 5 (u 14) < u 14 by omega] at back
  have := slot.small
  refine ⟨_,_,_,?_,debit',?_,remain,by omega,read_store _ _ _ _ (by omega),?_,?_,back⟩
  · intro i hi
    exact (kept i (by simp at hi; simp [hi])).trans (stable i hi)
  · exact (kept 11 (by decide)).trans target
  · exact bytes.same (fun i lo => store_outside _ _ _ _ _ (by omega))
  exact fun i lo hi => (store_outside _ _ _ _ _ (by omega)).trans (outside i lo)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
