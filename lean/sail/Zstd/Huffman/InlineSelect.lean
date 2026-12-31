import Zstd.Huffman.InlineChunkVerifier
import Zstd.Sequence.StatesBits
import Zstd.Huffman.EmitSelect

/-! Set the exclusive destination bound and align the next group
    of one to five codes with the top of the machine word. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

private theorem chooseCount (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1309) u m)
    (count : u 14 = n) (small : n < 2^31) :
    ∃ k v, v 17 = min 5 n ∧ (∀ i, i ∉ [5,17] → v i = u i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+1313) v m := by
  have code : ChunkCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_chunk
  have trace := code.choose rv u
  dsimp only at trace
  rw [count,show rv.plus 0 5 = 5 from rfl] at trace
  by_cases short : n < 5
  · rw [if_pos short] at trace
    refine ⟨_,_,?_,?_,hit.then_tail verifier_image (by decide) trace⟩
    · change rv.plus (u 14) 0 = _
      rw [count,Nat.min_eq_right (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    intro i free
    simp at free
    simp only [choose,put,free,↓reduceIte]
  rw [if_neg short] at trace
  have step := hit.then_tail verifier_image (by decide) trace
  refine ⟨_,_,?_,?_,step.then_tail verifier_image (by decide) (code.cap rv _)⟩
  · rw [Nat.min_eq_left (by omega)]
    rfl
  intro i free
  simp at free
  simp only [choose,put,free,↓reduceIte]

private theorem aligned (op : Alu) (u : Registers) :
    let v := align op u
    v 16 = op.left (u 6) (op.mask (op.subWord 0 (u 16)) 7 % 64) ∧
    v 17 = u 17 ∧ v 5 = op.plus 0 0 ∧
    v 6 = op.plus (op.plus (u 11) (op.right (op.left (op.plus (u 17) (2^64-1)) 32) 32)) 1 ∧
    ∀ i, i ∉ [5,6,16] → v i = u i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i stable
  simp at stable
  simp only [align,put,stable,↓reduceIte]

theorem selectGroup (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1309) u m)
    (count : u 14 = n) (live : 0 < n) (small : n < 2^31)
    (fits : u 11+min 5 n < 2^64)
    (word : rv.left (u 6) (rv.mask (rv.subWord 0 (u 16)) 7 % 64) = Block.window input left 0) :
    ∃ k v, v 16 = Block.window input left 0 ∧ v 17 = min 5 n ∧ v 5 = 0 ∧
      v 6 = u 11+min 5 n ∧ (∀ i, i ∉ [5,6,16,17] → v i = u i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+1322) v m := by
  have code : ChunkCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_chunk
  obtain ⟨k,t,width,keep,path⟩ := chooseCount hit count small
  obtain ⟨value,n',zero,limit,same⟩ := aligned rv t
  rw [keep 6 (by decide),keep 16 (by decide),word] at value
  rw [keep 11 (by decide),width,endPtr (by omega) (by omega) fits] at limit
  refine ⟨_,_,value,n'.trans width,zero,limit,?_,
    path.then_tail verifier_image (by decide) (code.align rv _)⟩
  intro i free
  simp at free
  exact (same i (by simp [free])).trans (keep i (by simp [free]))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
