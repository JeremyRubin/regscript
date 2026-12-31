import Zstd.Paged.LiteralVisitVerifier
import Zstd.Huffman.QueueTraverse
import Zstd.Sequence.StatesBits

/-! On every positive request the active quota is positive.
    The machine can therefore skip the empty-stream bypass. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Emit (Cursor takeRAM)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

private theorem chooseStream (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+98) u m)
    (small : u 11 < 2^31) (avail : u 14 < 2^31) :
    ∃ k v, v 12 = min (u 11) (u 14) ∧ (∀ i, i ≠ 12 → v i = u i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+101) v m := by
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_dispatch
  have branch := code.choose rv u
  have fit : rv.addWord (u 11) 0 = u 11 := by
    change addw (u 11) 0 = _
    rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega),Nat.add_zero]
  dsimp only at branch
  rw [fit,show put u 12 (u 11) 12 = u 11 from rfl] at branch
  split at branch <;> rename_i test
  · rw [Nat.min_eq_left (by omega)]
    exact ⟨_,_,rfl,fun _ free => if_neg free,hit.then_tail verifier_image (by decide) branch⟩
  have path := hit.then_tail verifier_image (by decide) branch
  refine ⟨_,_,?_,?_,path.then_tail verifier_image (by decide) (code.all rv _)⟩
  · rw [Nat.min_eq_right (by omega)]
    exact Nat.mod_eq_of_lt (show u 14+0 < 2^64 by omega)
  intro i free
  simp only [put,free,↓reduceIte]

private theorem reserveFields (op : Alu) (u : Registers) (idx total : Nat) :
    let v := reserve op u idx total
    v 14 = op.subWord (u 14) (u 12) ∧ v 15 = op.subWord (op.signed 32 total) (u 12) ∧
    v 13 = op.plus (u 9) (op.left idx 4) ∧
    (∀ i, i ∉ [13,14,15] → v i = u i) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [reserve,put,free,↓reduceIte]

private theorem reserveRun (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+101) u m)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (avail : u 14 = available) (count : u 12 = n) (ok : n ≤ available) (live : 0 < n) :
    ∃ v, v 13 = u 9+16 * idx ∧ (∀ i, i ∉ [13,14,15] → v i = u i) ∧
      Link.AtPC Verifier.text domain s (fuel+9) (ZstdPC.emit+110)
        v (takeRAM m (u 9) total available n) := by
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_dispatch
  have desc := cur.toDescriptor
  have := cur.valid
  have := cur.symbols
  have := cur.bound
  obtain ⟨remaining,rest,ptr,same⟩ := reserveFields rv u idx total
  rw [avail,count,Block.wordDifference ok (by omega)] at remaining
  rw [count,show rv.signed 32 total = total from if_pos cur.bound,
    Block.wordDifference (by omega) cur.bound] at rest
  have shift : rv.left idx 4 = 16 * idx := by
    change slli idx 4 = _
    rw [slli,Nat.shiftLeft_eq]
    omega
  rw [shift,desc.addr _ (by omega)] at ptr
  refine ⟨_,ptr,same,?_⟩
  apply hit.then_segment verifier_image (by decide)
  rw [code.take,desc.addr 80 (by decide),desc.addr 12 (by decide),desc.addr 88 (by decide),count]
  refine Link.Reaches.load (desc.slot 80 (by decide)) cur.index ?_
  refine Link.Reaches.load (desc.slot 12 (by decide)) cur.count ?_
  dsimp only
  rw [remaining,rest,show rv.low (available-n) = available-n from Nat.mod_eq_of_lt (by omega),
    show rv.low (total-n) = total-n from Nat.mod_eq_of_lt (by omega),if_neg (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))

structure Dispatched (u v : Registers) (idx n left : Nat) : Prop where
  kept : Preserved u v
  request : v 11 = u 11
  dst : v 10 = u 10
  count : v 12 = n
  stream : v 13 = u 9+16 * idx
  amount : v 14 = n
  bits : v 15 = left

theorem dispatch (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+98) u m)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (avail : u 14 = available) (openSlot : 0 < available) (live : 0 < u 11) (small : u 11 < 2^31) :
    let n := min (u 11) available
    ∃ k v, Dispatched u v idx n left ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+112) v (takeRAM m (u 9) total available n) := by
  intro n
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_dispatch
  have := cur.bound
  have := cur.symbols
  have := cur.valid
  have := cur.fits
  have := cur.small
  have ok : n ≤ available := Nat.min_le_right _ _
  obtain ⟨k,v,size,stable,chosen⟩ := chooseStream hit small (by omega)
  rw [avail] at size
  change v 12 = n at size
  have same := stable 9 (by decide)
  obtain ⟨r,ptr,keep,path⟩ := reserveRun chosen
    (by rw [same]; exact cur : Cursor domain m (v 9) idx total segment available left)
    ((stable 14 (by decide)).trans avail) size ok (by omega)
  rw [same] at ptr path
  have count := (keep 12 (by decide)).trans size
  have kept (i : Nat) (hi : i ∉ [12,13,14,15]) : r i = u i := by
    simp at hi
    exact (keep i (by simp [hi])).trans (stable i (by omega))
  let next := put (put r 15 left) 14 n
  refine ⟨k+9+2,next,⟨?_,kept 11 (by decide),kept 10 (by decide),count,ptr,rfl,rfl⟩,?_⟩
  · intro i free
    simp [volatile] at free
    have hi : i ∉ [12,13,14,15] := by simp; omega
    have eq := kept i hi
    simp at hi
    simp only [next,put,hi,↓reduceIte,eq]
  apply path.then_segment verifier_image (by decide)
  rw [code.bits,ptr,show rv.plus (u 9+16 * idx) 24 = u 9+16 * idx+24
    from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => cur.mapped i (by omega) (by omega))
    (cur.take ok).residual ?_
  rw [count,show rv.signed 32 left = left from if_pos (by omega),
    show rv.plus n 0 = n from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
