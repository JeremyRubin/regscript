import VerifierFetch
import Zstd.Huffman.EmitAdvanceState
import Zstd.Huffman.EmitAdvanceDispatchVerifier
import Zstd.Sequence.StatesBits

/-! Reserve the smaller of the current request and active stream.
    The zero-availability path bypasses the refill and starts directly
    at the stream-end test. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}

theorem advanceEntry (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+238) u m)
    (desc : Descriptor domain (u 9)) (read : readLE m 4 (u 9+88) = available)
    (small : available < 2^31) :
    ∃ v, v 17 = available ∧ v 11 = 63 ∧ v 12 = 64 ∧ v 13 = 4096 ∧ v 14 = 8 ∧
      (∀ i, i ∉ [11,12,13,14,17] → v i = u i) ∧
      Link.AtPC Verifier.text domain s (fuel+6) (ZstdPC.emit+249) v m := by
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_dispatch
  refine ⟨streamEntry rv u available,if_pos small,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i free
    simp at free
    simp only [streamEntry,put,free,↓reduceIte]
  apply hit.then_segment verifier_image (by decide)
  rw [code.entry,desc.addr 88 (by decide)]
  exact Link.Reaches.load (desc.slot 88 (by decide)) read (Link.Reaches.tail _ _ _ _)

private theorem chooseStream (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+249) u m)
    (small : u 8 < 2^31) (avail : u 17 < 2^31) :
    ∃ k v, v 15 = min (u 8) (u 17) ∧ (∀ i, i ≠ 15 → v i = u i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+252) v m := by
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_dispatch
  have branch := code.choose rv u
  dsimp only at branch
  split at branch <;> rename_i test
  · refine ⟨_,_,?_,fun _ free => if_neg free,hit.then_tail verifier_image (by decide) branch⟩
    rw [Nat.min_eq_left (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have path := hit.then_tail verifier_image (by decide) branch
  refine ⟨_,_,?_,?_,path.then_tail verifier_image (by decide) (code.all rv _)⟩
  · rw [Nat.min_eq_right (by omega)]
    exact Nat.mod_eq_of_lt (show u 17+0 < 2^64 by omega)
  intro i free
  simp only [put,free,↓reduceIte]

private theorem reserveFields (op : Alu) (u : Registers) (idx total : Nat) :
    let v := reserve op u idx total
    v 5 = op.subWord (u 17) (u 15) ∧ v 6 = op.subWord (op.signed 32 total) (u 15) ∧
    v 16 = op.plus (u 9) (op.left idx 4) ∧
    (∀ i, i ∉ [5,6,16] → v i = u i) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [reserve,put,free,↓reduceIte]

private theorem reserveRun (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+252) u m)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (avail : u 17 = available) (count : u 15 = n) (ok : n ≤ available) :
    ∃ v, v 5 = available-n ∧ v 16 = u 9+16 * idx ∧ (∀ i, i ∉ [5,6,16] → v i = u i) ∧
      Link.AtPC Verifier.text domain s (fuel+9) (if available = 0 then ZstdPC.emit+336 else ZstdPC.emit+261)
        v (takeRAM m (u 9) total available n) := by
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_dispatch
  have desc := cur.toDescriptor
  have := cur.valid
  have := cur.symbols
  have := cur.bound
  have := cur.fits
  obtain ⟨remaining,rest,ptr,same⟩ := reserveFields rv u idx total
  rw [avail,count,Block.wordDifference ok (by omega)] at remaining
  rw [count,show rv.signed 32 total = total from if_pos cur.bound,
    Block.wordDifference (by omega) cur.bound] at rest
  have shift : rv.left idx 4 = 16 * idx := by
    change slli idx 4 = _
    rw [slli,Nat.shiftLeft_eq]
    omega
  rw [shift,desc.addr _ (by omega)] at ptr
  refine ⟨_,remaining,ptr,same,?_⟩
  apply hit.then_segment verifier_image (by decide)
  rw [code.take,desc.addr 80 (by decide),desc.addr 12 (by decide),desc.addr 88 (by decide),avail]
  refine Link.Reaches.load (desc.slot 80 (by decide)) cur.index ?_
  refine Link.Reaches.load (desc.slot 12 (by decide)) cur.count ?_
  dsimp only
  rw [remaining,rest,show rv.low (available-n) = available-n from Nat.mod_eq_of_lt (by omega),
    show rv.low (total-n) = total-n from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl (Link.Reaches.store rfl ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

structure Dispatched (u v : Registers) (idx n left : Nat) : Prop where
  count : v 15 = n
  bits : v 5 = left
  amount : v 17 = n
  source : v 16 = u 9+16 * idx
  same : ∀ i, i ∉ [5,6,15,16,17] → v i = u i

theorem dispatch (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+249) u m)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (avail : u 17 = available) (small : u 8 < 2^31) :
    let n := min (u 8) available
    ∃ k v, Dispatched u v idx n (if available = 0 then 0 else left) ∧
      Link.AtPC Verifier.text domain s k (if available = 0 then ZstdPC.emit+336 else ZstdPC.emit+263)
        v (takeRAM m (u 9) total available n) := by
  intro n
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_dispatch
  have := cur.bound
  have := cur.symbols
  have := cur.valid
  have := cur.fits
  have := cur.small
  have ok : n ≤ available := Nat.min_le_right _ _
  obtain ⟨k,v,size,stable,chosen⟩ := chooseStream hit small (by omega)
  rw [avail] at size
  change v 15 = n at size
  have same := stable 9 (by decide)
  obtain ⟨r,remaining,ptr,keep,path⟩ := reserveRun chosen
    (by rw [same]; exact cur : Cursor domain m (v 9) idx total segment available left)
    ((stable 17 (by decide)).trans avail) size ok
  rw [same] at ptr path
  have count := (keep 15 (by decide)).trans size
  have kept (i : Nat) (hi : i ∉ [5,6,15,16,17]) : r i = u i := by
    simp at hi
    exact (keep i (by simp [hi])).trans (stable i (by omega))
  by_cases empty : available = 0
  · rw [if_pos empty] at path
    rw [if_pos empty,if_pos empty]
    refine ⟨_,_,⟨count,by omega,?_,ptr,kept⟩,path⟩
    rw [keep 17 (by decide),stable 17 (by decide)]
    omega
  rw [if_neg empty] at path
  rw [if_neg empty,if_neg empty]
  let next := put (put r 5 left) 17 n
  refine ⟨k+9+2,next,⟨count,rfl,rfl,ptr,?_⟩,?_⟩
  · intro i free
    have eq := kept i free
    simp at free
    simp only [next,put,free,↓reduceIte,eq]
  apply path.then_segment verifier_image (by decide)
  rw [code.bits,ptr,show rv.plus (u 9+16 * idx) 24 = u 9+16 * idx+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => cur.mapped i (by omega) (by omega))
    (cur.take ok).residual ?_
  rw [count,show rv.signed 32 left = left from if_pos (by omega),
    show rv.plus n 0 = n from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
