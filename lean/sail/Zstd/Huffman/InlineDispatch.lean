import Zstd.Huffman.InlineEntry
import Zstd.Sequence.StatesBits

/-! Reserve the active stream's share, preserving the full request
    in x10 for the dispatch tail. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

private theorem chooseStream (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1253) u m)
    (small : u 10 < 2^31) (avail : u 15 < 2^31) :
    ∃ k v, v 12 = min (u 10) (u 15) ∧ (∀ i, i ≠ 12 → v i = u i) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+1256) v m := by
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_dispatch
  have branch := code.choose rv u
  dsimp only at branch
  split at branch <;> rename_i test
  · refine ⟨_,_,?_,fun _ free => if_neg free,hit.then_tail verifier_image (by decide) branch⟩
    rw [Nat.min_eq_left (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have path := hit.then_tail verifier_image (by decide) branch
  refine ⟨_,_,?_,?_,path.then_tail verifier_image (by decide) (code.all rv _)⟩
  · rw [Nat.min_eq_right (by omega)]
    exact Nat.mod_eq_of_lt (show u 15+0 < 2^64 by omega)
  intro i free
  simp only [put,free,↓reduceIte]

private theorem reserveFields (op : Alu) (u : Registers) (idx total : Nat) :
    let v := reserve op u idx total
    v 14 = op.subWord (u 15) (u 12) ∧ v 16 = op.subWord (op.signed 32 total) (u 12) ∧
    v 13 = op.plus (op.plus (u 2) 112) (op.left idx 4) ∧
    (∀ i, i ∉ [13,14,16,17] → v i = u i) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [reserve,put,free,↓reduceIte]

private theorem reserveRun (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1256) u m)
    (cur : Cursor domain m (u 2+96) idx total segment available left)
    (avail : u 15 = available) (count : u 12 = n) (ok : n ≤ available) (openSlot : 0 < available) :
    ∃ v, v 13 = u 2+96+16 * idx+16 ∧ (∀ i, i ∉ [13,14,16,17] → v i = u i) ∧
      Link.AtPC Verifier.text domain s (fuel+10) (ZstdPC.block+1266)
        v (takeRAM m (u 2+96) total available n) := by
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_dispatch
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
  rw [shift,show rv.plus (u 2) 112 = u 2+112 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (u 2+112) (16 * idx) = u 2+112+16 * idx from Nat.mod_eq_of_lt (by omega),
    show u 2+112+16 * idx = u 2+96+16 * idx+16 by omega] at ptr
  refine ⟨_,ptr,same,?_⟩
  apply hit.then_segment verifier_image (by decide)
  rw [code.take,show rv.plus (u 2) 176 = u 2+96+80 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (u 2) 108 = u 2+96+12 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (u 2) 184 = u 2+96+88 from Nat.mod_eq_of_lt (by omega),avail]
  refine Link.Reaches.load (desc.slot 80 (by decide)) cur.index ?_
  refine Link.Reaches.load (desc.slot 12 (by decide)) cur.count ?_
  dsimp only
  rw [remaining,rest,show rv.low (available-n) = available-n from Nat.mod_eq_of_lt (by omega),
    show rv.low (total-n) = total-n from Nat.mod_eq_of_lt (by omega),if_neg (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))

structure Dispatched (u v : Registers) (idx n left : Nat) : Prop where
  kept : Block.IterHeld u v
  request : v 10 = u 10
  dst : v 11 = u 11
  count : v 12 = n
  stream : v 13 = u 2+96+16 * idx+16
  amount : v 14 = n
  frame : v 15 = u 18
  bits : v 16 = left
  limit : v 19 = 63
  step : v 24 = 8

theorem dispatch (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1253) u m)
    (cur : Cursor domain m (u 2+96) idx total segment available left)
    (avail : u 15 = available) (openSlot : 0 < available) (small : u 10 < 2^31) (frame : u 18 < 2^64) :
    let n := min (u 10) available
    ∃ k v, Dispatched u v idx n left ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+1271) v (takeRAM m (u 2+96) total available n) := by
  intro n
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_dispatch
  have := cur.bound
  have := cur.symbols
  have := cur.valid
  have := cur.fits
  have := cur.small
  have ok : n ≤ available := Nat.min_le_right _ _
  obtain ⟨k,v,size,stable,chosen⟩ := chooseStream hit small (by omega)
  rw [avail] at size
  change v 12 = n at size
  have same := stable 2 (by decide)
  obtain ⟨r,ptr,keep,path⟩ := reserveRun chosen
    (by rw [same]; exact cur : Cursor domain m (v 2+96) idx total segment available left)
    ((stable 15 (by decide)).trans avail) size ok openSlot
  rw [same] at ptr path
  have count := (keep 12 (by decide)).trans size
  have kept (i : Nat) (hi : i ∉ [12,13,14,16,17]) : r i = u i := by
    simp at hi
    exact (keep i (by simp [hi])).trans (stable i (by omega))
  let next := put (put (put (put (put r 16 left) 14 n) 15 (u 18)) 19 63) 24 8
  refine ⟨k+10+5,next,⟨?_,kept 10 (by decide),kept 11 (by decide),count,ptr,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  · intro i free
    simp at free
    have eq := kept i (by simp [free])
    simp only [next,put,free,↓reduceIte,eq]
  apply path.then_segment verifier_image (by decide)
  rw [code.bits,ptr,show rv.plus (u 2+96+16 * idx+16) 8 = u 2+96+16 * idx+24
    from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => cur.mapped i (by omega) (by omega))
    (cur.take ok).residual ?_
  rw [startStream,count,kept 18 (by decide),show rv.signed 32 left = left from if_pos (by omega),
    show rv.plus n 0 = n from Nat.mod_eq_of_lt (by omega),
    show rv.plus (u 18) 0 = u 18 from Nat.mod_eq_of_lt frame]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
