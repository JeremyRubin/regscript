import VerifierFetch
import Zstd.Huffman.EmitSelectVerifier
import Zstd.Sequence.StatesBits
import Zstd.Huffman.EmitState

/-! Set the exclusive destination bound and align the next group
    of one to five codes with the top of the machine word. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

private theorem chooseCount (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+301) u m)
    (count : u 17 = n) (small : n < 2^31) :
    ∃ k v, v 6 = min 5 n ∧ (∀ i, i ∉ [6,7] → v i = u i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+305) v m := by
  have code : ChunkCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_chunk
  have trace := code.choose rv u
  dsimp only at trace
  rw [count,show rv.plus 0 5 = 5 from rfl] at trace
  by_cases short : n < 5
  · rw [if_pos short] at trace
    refine ⟨_,_,?_,?_,hit.then_tail verifier_image (by decide) trace⟩
    · change rv.plus (u 17) 0 = _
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

theorem endPtr (pos : 0 < n) (small : n ≤ 5) (fits : dst+n < 2^64) :
    rv.plus (rv.plus dst (rv.right (rv.left (rv.plus n (2^64-1)) 32) 32)) 1 = dst+n := by
  have pred' : rv.plus n (2^64-1) = n-1 := by
    change (n+(2^64-1))%2^64 = n-1
    omega
  have extend : rv.right (rv.left (n-1) 32) 32 = n-1 := by
    change (((n-1) <<< 32) % 2^64) >>> 32 = n-1
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega
  rw [pred',extend,show rv.plus dst (n-1) = dst+(n-1) from Nat.mod_eq_of_lt (by omega),
    ← Nat.add_sub_assoc pos]
  change (dst+n-1+1)%2^64 = dst+n
  rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt fits]

private theorem aligned (op : Alu) (u : Registers) :
    let v := align op u
    v 5 = op.left (u 28) (op.mask (op.subWord 0 (u 5)) 7 % 64) ∧
    v 6 = u 6 ∧ v 7 = op.plus 0 0 ∧
    v 28 = op.plus (op.plus (u 10) (op.right (op.left (op.plus (u 6) (2^64-1)) 32) 32)) 1 ∧
    ∀ i, i ∉ [5,7,28] → v i = u i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i stable
  simp at stable
  simp only [align,put,stable,↓reduceIte]

theorem selectGroup (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+301) u m)
    (count : u 17 = n) (live : 0 < n) (small : n < 2^31)
    (fits : u 10+min 5 n < 2^64)
    (word : rv.left (u 28) (rv.mask (rv.subWord 0 (u 5)) 7 % 64) = Block.window input left 0) :
    ∃ k v, v 5 = Block.window input left 0 ∧ v 6 = min 5 n ∧ v 7 = 0 ∧
      v 28 = u 10+min 5 n ∧ (∀ i, i ∉ [5,6,7,28] → v i = u i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+314) v m := by
  have code : ChunkCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_chunk
  obtain ⟨k,t,width,keep,path⟩ := chooseCount hit count small
  obtain ⟨value,n',zero,limit,same⟩ := aligned rv t
  rw [keep 28 (by decide),keep 5 (by decide),word] at value
  rw [keep 10 (by decide),width,endPtr (by omega) (by omega) fits] at limit
  refine ⟨_,_,value,n'.trans width,zero,limit,?_,
    path.then_tail verifier_image (by decide) (code.align rv _)⟩
  intro i free
  simp at free
  exact (same i (by simp [free])).trans (keep i (by simp [free]))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
