import Zstd.Paged.LiteralChunkVerifier
import Zstd.Sequence.StatesBits
import Zstd.Huffman.EmitSelect

/-! Set the exclusive destination bound and align the next group
    of one to five codes with the top of the machine word. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Emit (endPtr)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

private theorem chooseCount (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+150) u m)
    (count : u 14 = n) (small : n < 2^31) :
    ∃ k v, v 16 = min 5 n ∧ (∀ i, i ∉ [16,17] → v i = u i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+154) v m := by
  have code : ChunkCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_chunk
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
    v 15 = op.left (u 5) (op.mask (op.subWord 0 (u 15)) 7 % 64) ∧
    v 16 = u 16 ∧ v 17 = op.plus 0 0 ∧
    v 5 = op.plus (op.plus (u 10) (op.right (op.left (op.plus (u 16) (2^64-1)) 32) 32)) 1 ∧
    ∀ i, i ∉ [5,15,17] → v i = u i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i stable
  simp at stable
  simp only [align,put,stable,↓reduceIte]

theorem selectGroup (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+150) u m)
    (count : u 14 = n) (live : 0 < n) (small : n < 2^31)
    (fits : u 10+min 5 n < 2^64)
    (word : rv.left (u 5) (rv.mask (rv.subWord 0 (u 15)) 7 % 64) = Block.window input left 0) :
    ∃ k v, v 15 = Block.window input left 0 ∧ v 16 = min 5 n ∧ v 17 = 0 ∧
      v 5 = u 10+min 5 n ∧ (∀ i, i ∉ [5,15,16,17] → v i = u i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+163) v m := by
  have code : ChunkCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_chunk
  obtain ⟨k,t,width,keep,path⟩ := chooseCount hit count small
  obtain ⟨value,n',zero,limit,same⟩ := aligned rv t
  rw [keep 5 (by decide),keep 15 (by decide),word] at value
  rw [keep 10 (by decide),width,endPtr (by omega) (by omega) fits] at limit
  refine ⟨_,_,value,n'.trans width,zero,limit,?_,
    path.then_tail verifier_image (by decide) (code.align rv _)⟩
  intro i free
  simp at free
  exact (same i (by simp [free])).trans (keep i (by simp [free]))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
