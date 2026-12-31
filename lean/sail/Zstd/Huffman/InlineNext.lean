import Zstd.Huffman.InlineState
import Zstd.Huffman.InlineAdvanceVerifier
import Zstd.Sequence.StatesBits

/-! Complete one cursor and clamp the next quota to the number
    of available symbols. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

def SelectKept (u v : Registers) :=
  ∀ i, i ∉ [14,13,15] → v i = u i

theorem SelectKept.trans (p : SelectKept u v) (q : SelectKept v r) :
    SelectKept u r := fun i free => (q i free).trans (p i free)

theorem SelectKept.held (p : SelectKept u v) : Block.IterHeld u v := by
  intro i free
  simp at free
  exact p i (by simp [free])

private theorem advanceFields (op : Alu) (u : Registers) (idx segment total : Nat) :
    let v := nextStream op u idx segment total
    v 15 = op.plus (op.signed 32 idx) 1 ∧ v 14 = op.signed 32 segment ∧
    v 13 = op.signed 32 total ∧ SelectKept u v := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [nextStream,put,free,↓reduceIte]

private theorem increment (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1347) u m)
    (cur : Cursor domain m (u 2+96) idx total segment 0 0) :
    ∃ k v, SelectKept u v ∧ v 14 = min segment total ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+1248) v (storeLE m 4 (u 2+96+80) (idx+1)) := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_advance
  have desc := cur.toDescriptor
  have := cur.valid
  have := cur.bound
  have := cur.fits
  obtain ⟨next,width,count,same⟩ := advanceFields rv u idx segment total
  rw [show rv.signed 32 idx = idx from if_pos (by omega),
    show rv.plus idx 1 = idx+1 from Nat.mod_eq_of_lt (by omega)] at next
  rw [show rv.signed 32 segment = segment from if_pos cur.size] at width
  rw [show rv.signed 32 total = total from if_pos cur.bound] at count
  let v := nextStream rv u idx segment total
  have step : Link.AtPC Verifier.text domain s (fuel+6)
      (if segment < total then ZstdPC.block+1248 else ZstdPC.block+1353) v
      (storeLE m 4 (u 2+96+80) (idx+1)) := by
    apply hit.then_segment verifier_image (by decide)
    rw [code.select,show rv.plus (u 2) 176 = u 2+96+80 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (u 2) 180 = u 2+96+84 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (u 2) 108 = u 2+96+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (desc.slot 80 (by decide)) cur.index ?_
    refine Link.Reaches.load (desc.slot 84 (by decide)) cur.length ?_
    refine Link.Reaches.load (desc.slot 12 (by decide)) cur.count ?_
    dsimp only
    rw [next,width,count,show rv.low (idx+1) = idx+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  split at step <;> rename_i test
  · rw [Nat.min_eq_left (by omega)]
    exact ⟨_,_,same,width,step⟩
  have last := code.last rv v
  change v 13 = total at count
  rw [count,show rv.plus total 0 = total from Nat.mod_eq_of_lt (by omega)] at last
  rw [Nat.min_eq_right (by omega)]
  refine ⟨_,_,same.trans ?_,rfl,step.then_tail verifier_image (by decide) last⟩
  intro i free
  simp at free
  exact if_neg free.1

theorem installNext (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1347) u m)
    (cur : Cursor domain m (u 2+96) idx total segment 0 0) :
    ∃ k v, SelectKept u v ∧ v 14 = min segment total ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+1249) v
        (advanceRAM m (u 2+96) idx total segment 0) := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_advance
  obtain ⟨k,v,same,value,ready⟩ := increment hit cur
  have := cur.bound
  have := cur.fits
  refine ⟨k+1,v,same,value,?_⟩
  apply ready.then_segment verifier_image (by decide)
  rw [code.save,same 2 (by decide),show rv.plus (u 2) 184 = u 2+96+88 from Nat.mod_eq_of_lt (by omega),value,
    show rv.low (min segment total) = min segment total from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

theorem continueRun (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1249) u m)
    (slot : Mapped domain 8 (u 2+24)) (fits : u 2+24 < 2^64)
    (count : u 12 ≤ u 10) (small : u 10 < 2^31) (limit : u 14 < 2^31) :
    ∃ v, Block.IterHeld u v ∧ v 10 = u 10-u 12 ∧ v 11 = u 11 ∧
      v 12 = readLE m 8 (u 2+24) ∧ v 15 = u 14 ∧
      Link.AtPC Verifier.text domain s (fuel+4)
        (if u 10 = u 12 then ZstdPC.block+1368 else ZstdPC.block+1253) v m := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_advance
  let v := put (put (put u 10 (u 10-u 12)) 15 (u 14)) 12 (readLE m 8 (u 2+24))
  refine ⟨v,?_,rfl,rfl,rfl,rfl,?_⟩
  · intro i hi
    simp at hi
    simp only [v,put,hi,↓reduceIte]
  apply hit.then_segment verifier_image (by decide)
  rw [code.more,show rv.plus (u 2) 24 = u 2+24 from Nat.mod_eq_of_lt fits,
    Block.wordDifference count small,show rv.plus (u 14) 0 = u 14 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load slot rfl ?_
  dsimp only
  rw [show put (put (put u 10 (u 10-u 12)) 15 (u 14)) 12 (readLE m 8 (u 2+24)) 10 = u 10-u 12 from rfl]
  split
  · rw [if_pos (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
