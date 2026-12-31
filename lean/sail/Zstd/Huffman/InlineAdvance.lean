import Zstd.Huffman.InlineNext
import Zstd.Huffman.EmitAdvancePartMemory

/-! Refuse trailing bits on a complete stream. For a partial stream
    the quota is still positive, so the index remains unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

private theorem checkEnd (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1345) u m)
    (cur : Cursor domain m (u 2+96) idx total segment 0 left)
    (src : u 13 = u 2+96+16 * idx+16) :
    Link.AtPC Verifier.text domain s (fuel+2)
      (if left ≠ 0 then ZstdPC.block+502 else ZstdPC.block+1347) (put u 13 left) m := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_advance
  have := cur.valid
  have := cur.small
  have := cur.fits
  apply hit.then_segment verifier_image (by decide)
  rw [code.exactEnd,src,
    show rv.plus (u 2+96+16 * idx+16) 8 = u 2+96+16 * idx+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => cur.mapped i (by omega) (by omega)) cur.residual ?_
  rw [show rv.signed 32 left = left from if_pos (by omega)]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem boundary (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1344) u m)
    (cur : Cursor domain m (u 2+96) idx total segment available left)
    (src : u 13 = u 2+96+16 * idx+16) (avail : u 14 = available) :
    if available = 0 ∧ left ≠ 0 then
      ∃ k v, SelectKept u v ∧ Link.AtPC Verifier.text domain s k (ZstdPC.block+502) v m
    else
      ∃ k v, SelectKept u v ∧ v 14 = (if available = 0 then min segment total else available) ∧
        Link.AtPC Verifier.text domain s k (ZstdPC.block+1249) v
          (advanceRAM m (u 2+96) idx total segment available) := by
  have branch := zstd_inline_advance.someLeft rv u
  rw [avail] at branch
  by_cases empty : available = 0
  · clear avail
    subst available
    rw [if_neg (by simp)] at branch
    have checked := checkEnd (hit.then_tail verifier_image (by decide) branch) cur src
    have same : SelectKept u (put u 13 left) := by
      intro i free
      simp at free
      exact if_neg free.2.1
    by_cases bad : left ≠ 0
    · rw [if_pos bad] at checked
      rw [if_pos ⟨rfl,bad⟩]
      exact ⟨_,_,same,checked⟩
    have zero : left = 0 := by omega
    subst left
    rw [if_neg bad] at checked
    rw [if_neg (by simp),if_pos rfl]
    obtain ⟨k,v,keep,width,ok⟩ := installNext checked cur
    exact ⟨k,v,same.trans keep,width,ok⟩
  rw [if_pos empty] at branch
  rw [if_neg (by simp [empty]),if_neg empty,advanceRAM,if_neg empty]
  exact ⟨_,u,fun _ _ => rfl,avail,hit.then_tail verifier_image (by decide) branch⟩

private theorem reloadAvailable
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1343) u m)
    (cur : Cursor domain m (u 2+96) idx total segment available left) :
    Link.AtPC Verifier.text domain s (fuel+1) (ZstdPC.block+1344) (put u 14 available) m := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_advance
  have := cur.symbols
  have := cur.bound
  have := cur.fits
  apply hit.then_segment verifier_image (by decide)
  rw [code.available,show rv.plus (u 2) 184 = u 2+96+88 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (cur.toDescriptor.slot 88 (by decide)) cur.capacity ?_
  rw [show rv.signed 32 available = available from if_pos (by omega)]
  exact Link.Reaches.tail _ _ _ _

theorem advance (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1343) u m)
    (cur : Cursor domain m (u 2+96) idx total segment available left)
    (src : u 13 = u 2+96+16 * idx+16) (slot : Mapped domain 8 (u 2+24))
    (count : u 12 ≤ u 10) (small : u 10 < 2^31) :
    if available = 0 ∧ left ≠ 0 then
      ∃ k v, Block.IterHeld u v ∧ Link.AtPC Verifier.text domain s k (ZstdPC.block+502) v m
    else
      ∃ k v, Block.IterHeld u v ∧ v 11 = u 11 ∧ v 10 = u 10-u 12 ∧
        v 12 = readLE m 8 (u 2+24) ∧ v 15 = nextAvailable total segment available ∧
        Link.AtPC Verifier.text domain s k (if u 10 = u 12 then ZstdPC.block+1368 else ZstdPC.block+1253) v
          (advanceRAM m (u 2+96) idx total segment available) := by
  have path := reloadAvailable hit cur
  have stable : SelectKept u (put u 14 available) := by
    intro i hi
    simp at hi
    exact if_neg hi.1
  have run := boundary path cur src rfl
  split at run <;> rename_i test
  · obtain ⟨j,r,same,reject⟩ := run
    rw [if_pos test]
    exact ⟨j,r,(stable.trans same).held,reject⟩
  rw [if_neg test]
  obtain ⟨j,r,same,avail,more⟩ := run
  have regs := stable.trans same
  have remaining := regs 12 (by decide)
  have := cur.bound
  have := cur.symbols
  have := cur.fits
  have size := regs 10 (by decide)
  have sp := regs 2 (by decide)
  change Link.AtPC _ _ _ _ _ _ (advanceRAM m (u 2+96) idx total segment available) at more
  obtain ⟨w,saved,n,dst,base,current,done⟩ := continueRun more (by rw [sp]; exact slot)
    (by omega) (by omega) (by omega) (by rw [avail]; split <;> omega)
  rw [size,remaining] at done n
  rw [sp] at base
  have restore : w 12 = readLE m 8 (u 2+24) :=
    base.trans (read_same _ _ fun i lo hi => advanceRAM.outside _ _ _ _ _ _ i (by omega) (by omega))
  exact ⟨_,w,fun i hi => (saved i hi).trans (regs.held i hi),dst.trans (regs 11 (by decide)),
    n,restore,current.trans avail,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
