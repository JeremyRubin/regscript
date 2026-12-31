import VerifierFetch
import Zstd.Huffman.EmitAdvanceState
import Zstd.Huffman.EmitAdvanceVerifier
import Zstd.Sequence.StatesBits

/-! Increment the stream index and install the next symbol count.
    A short final segment is clamped to the remaining literal count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}

private theorem advanceFields (op : Alu) (u : Registers) (idx segment total : Nat) :
    let v := nextStream op u idx segment total
    v 17 = op.plus (op.signed 32 idx) 1 ∧ v 5 = op.signed 32 segment ∧
    v 16 = op.signed 32 total ∧ SelectKept u v := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [nextStream,put,free,↓reduceIte]

private theorem increment (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+339) u m)
    (cur : Cursor domain m (u 9) idx total segment 0 0) :
    ∃ k v, SelectKept u v ∧ v 5 = min segment total ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+244) v (storeLE m 4 (u 9+80) (idx+1)) := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_advance
  have desc := cur.toDescriptor
  have := cur.valid
  have := cur.bound
  obtain ⟨next,width,count,same⟩ := advanceFields rv u idx segment total
  rw [show rv.signed 32 idx = idx from if_pos (by omega),
    show rv.plus idx 1 = idx+1 from Nat.mod_eq_of_lt (by omega)] at next
  rw [show rv.signed 32 segment = segment from if_pos cur.size] at width
  rw [show rv.signed 32 total = total from if_pos cur.bound] at count
  let v := nextStream rv u idx segment total
  have step : Link.AtPC Verifier.text domain s (fuel+6)
      (if segment < total then ZstdPC.emit+244 else ZstdPC.emit+345) v
      (storeLE m 4 (u 9+80) (idx+1)) := by
    apply hit.then_segment verifier_image (by decide)
    rw [code.select,desc.addr 80 (by decide),desc.addr 84 (by decide),desc.addr 12 (by decide)]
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
  change v 16 = total at count
  rw [count,show rv.plus total 0 = total from Nat.mod_eq_of_lt (by omega)] at last
  rw [Nat.min_eq_right (by omega)]
  refine ⟨_,_,same.trans ?_,rfl,step.then_tail verifier_image (by decide) last⟩
  intro i free
  simp at free
  exact if_neg free.1

theorem installNext (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+339) u m)
    (cur : Cursor domain m (u 9) idx total segment 0 0) :
    ∃ k v, SelectKept u v ∧ v 5 = min segment total ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+245) v
        (advanceRAM m (u 9) idx total segment 0) := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_advance
  obtain ⟨k,v,same,value,ready⟩ := increment hit cur
  have := cur.bound
  refine ⟨k+1,v,same,value,?_⟩
  apply ready.then_segment verifier_image (by decide)
  rw [code.save,same 9 (by decide),cur.toDescriptor.addr 88 (by decide),value,
    show rv.low (min segment total) = min segment total from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

private theorem continuation (op : Alu) (u : Registers) :
    let v := continueStream op u
    AdvanceKept u v ∧ v 8 = op.subWord (u 8) (u 15) ∧
      v 17 = op.plus (u 5) 0 ∧ v 20 = op.plus 0 1 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro i free
  simp at free
  simp only [continueStream,put,free,↓reduceIte]

theorem continueRun (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+245) u m)
    (count : u 15 ≤ u 8) (small : u 8 < 2^31) (limit : u 5 < 2^31) :
    ∃ v, AdvanceKept u v ∧ v 8 = u 8-u 15 ∧ v 17 = u 5 ∧ v 20 = 1 ∧
      Link.AtPC Verifier.text domain s (fuel+4)
        (if u 8 = u 15 then ZstdPC.emit+360 else ZstdPC.emit+249) v m := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_advance
  have more := code.more rv u
  obtain ⟨keep,remaining,avail,flag⟩ := continuation rv u
  rw [Block.wordDifference count small] at remaining
  rw [show rv.plus (u 5) 0 = u 5 from Nat.mod_eq_of_lt (by omega)] at avail
  dsimp only at more
  rw [remaining] at more
  refine ⟨_,keep,remaining,avail,flag,?_⟩
  split <;> rename_i test
  · rw [if_pos (by omega)] at more
    exact hit.then_tail verifier_image (by decide) more
  rw [if_neg (by omega)] at more
  exact hit.then_tail verifier_image (by decide) more

theorem failed (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+347) u m) :
    Link.AtPC Verifier.text domain s (fuel+2) (ZstdPC.emit+360) (put u 20 0) m :=
  hit.then_tail verifier_image (by decide) (zstd_emit_advance.failed rv _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
