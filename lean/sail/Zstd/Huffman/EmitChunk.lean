import Zstd.Huffman.EmitSelect
import Zstd.Huffman.EmitDebit
import Zstd.Huffman.EmitGroup

/-! The complete symbol group. Even when the group's budget
    check fails, every store lies inside the reserved output span. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

structure BitSlot (domain : Nat → Prop) (m : RAM) (ptr dst n left : Nat) : Prop where
  fits : ptr+28 ≤ 2^64
  slot : Mapped domain 4 (ptr+24)
  value : readLE m 4 (ptr+24) = left
  small : left < 2^31
  apart : ptr+28 ≤ dst ∨ dst+n ≤ ptr+24

def EmitKept (u v : Registers) :=
  ∀ i, i ∉ [5,6,7,10,17,19,20,28,29,30,31] → v i = u i

def RunResult (domain : Nat → Prop) (u : Registers) (m : RAM) (s : Cpu)
    (old : ByteArray) (left n : Nat) (out : Option (Nat × ByteArray)) : Prop :=
  match out with
  | none => ∃ k v a, EmitKept u v ∧
      (∀ i, (i < u 10 ∨ u 10+n ≤ i) → (i < u 16+24 ∨ u 16+28 ≤ i) → a i = m i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+347) v a
  | some (next,output) => ∃ k v a, EmitKept u v ∧
      v 5 = next ∧ v 10 = u 10+n ∧ v 17 = u 17-n ∧
      next ≤ left ∧ readLE a 4 (u 16+24) = next ∧ Appended old output a (u 10) n ∧
      (∀ i, (i < u 10 ∨ u 10+n ≤ i) → (i < u 16+24 ∨ u 16+28 ≤ i) → a i = m i) ∧
      Link.AtPC Verifier.text domain s k (if n < u 17 then ZstdPC.emit+263 else ZstdPC.emit+335) v a

theorem chunkRun (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+301) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (span : OutputSpan domain (u 18) work (u 10) (min 5 (u 17)))
    (slot : BitSlot domain m (u 16) (u 10) (min 5 (u 17)) left)
    (live : 0 < u 17) (small : u 17 < 2^31) (bits : u 12 = 64) (offset : u 13 = 4096)
    (loaded : rv.left (u 28) (rv.mask (rv.subWord 0 (u 5)) 7 % 64) = Block.window input left 0) :
    RunResult domain u m s old left (min 5 (u 17))
      (Zstd.scalar lookup log input left old (min 5 (u 17))) := by
  obtain ⟨k,r,word,size,zero,limit,keep,entry⟩ := selectGroup hit rfl live small span.fits loaded
  have rows : CodeTable domain m (r 18) work lookup log := by rw [keep 18 (by decide)]; exact table
  have dest : OutputSpan domain (r 18) work (r 10) (min 5 (u 17)) := by
    rw [keep 18 (by decide),keep 10 (by decide)]
    exact span
  obtain ⟨j,v,a,out,target,_,same,outside,bytes,decoded,check⟩ :=
    group old entry rows dest (by omega) (by omega) (by rw [keep 10 (by decide)]; exact limit)
      word zero ((keep 12 (by decide)).trans bits) ((keep 13 (by decide)).trans offset)
  rw [keep 10 (by decide)] at target outside bytes
  have stable : EmitKept u v := by
    intro i hi
    simp at hi
    exact (same i (by simp [hi])).trans (keep i (by simp [hi]))
  have ptr := stable 16 (by decide)
  have apart := slot.apart
  have value : readLE a 4 (v 16+24) = left := by
    rw [ptr]
    exact (read_same _ _ fun i lo hi => outside i (by omega)).trans slot.value
  have run := debit check (by rw [ptr]; exact slot.fits) (by rw [ptr]; exact slot.slot)
    value slot.small ((same 17 (by decide)).trans (keep 17 (by decide)))
    ((same 6 (by decide)).trans size) small
  rw [decoded]
  split at run <;> rename_i test
  · rw [if_neg (by omega)]
    refine ⟨_,_,_,?_,fun i hi _ => outside i hi,run⟩
    intro i hi
    have ne : i ≠ 5 := by simp at hi; omega
    rw [put,if_neg ne,stable i hi]
  rw [if_pos (by omega)]
  obtain ⟨w,debit',remain,kept,back⟩ := run
  simp only [ptr,show 5 < u 17 ↔ min 5 (u 17) < u 17 by omega] at back
  have := slot.small
  refine ⟨_,_,_,?_,debit',?_,remain,by omega,read_store _ _ _ _ (by omega),?_,?_,back⟩
  · intro i hi
    exact (kept i (by simp at hi; simp [hi])).trans (stable i hi)
  · exact (kept 10 (by decide)).trans target
  · exact bytes.same (fun i lo => store_outside _ _ _ _ _ (by omega))
  exact fun i lo hi => (store_outside _ _ _ _ _ (by omega)).trans (outside i lo)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
