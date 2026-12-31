import Zstd.Huffman.InlineAdvance

/-! A completed visit updates at most one cursor, its quotas, the
    index, and the reserved output. The saved destination survives. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

theorem afterGroup (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1343) v a)
    (cur : Cursor domain a (u 2+96) idx (total-n) segment (available-n) next)
    (hn : min (u 10) available = n) (small : u 10 < 2^31)
    (stack : u 2+96+92 ≤ u 11) (slot : Mapped domain 8 (u 2+24))
    (kept : Block.IterHeld u v) (count : v 10 = u 10) (src : v 13 = u 2+96+16 * idx+16)
    (width : v 12 = n) (target : v 11 = u 11+n) (budget : next ≤ left)
    (written : Appended old output a (u 11) n) (outside : PartOutside (view u) m a idx n) :
    PartResult domain u m s old idx total segment available left
      (if available-n = 0 ∧ next ≠ 0 then none else some (next,output)) := by
  have sp := kept 2 (by decide)
  have atV : Cursor domain a (v 2+96) idx (total-n) segment (available-n) next := by
    rw [sp]
    exact cur
  have path := advance hit atV (by rw [sp,src]) (by rw [sp]; exact slot) (by omega) (by omega)
  split at path <;> rename_i test
  · rw [if_pos test]
    obtain ⟨k,w,keep,bad⟩ := path
    exact ⟨k,w,a,fun i hi => (keep i hi).trans (kept i hi),by rw [hn]; exact outside,bad⟩
  rw [if_neg test]
  obtain ⟨k,w,keep,dst,remaining,base,avail,back⟩ := path
  rw [count,width,sp] at back
  rw [sp] at base
  have restore : w 12 = readLE m 8 (u 2+24) := by
    refine base.trans (read_same _ _ ?_)
    intro i lo hi
    have stable := outside i
    simp only [view] at stable
    exact stable (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨index,size,length,quota,bits⟩ := cur.fields
  unfold PartResult
  dsimp only
  rw [hn]
  refine ⟨k,w,_,⟨fun i hi => (keep i hi).trans (kept i hi),restore,
    by rw [remaining,count,width],dst.trans target,avail,index,size,length,quota,bits,
    budget,?_,?_⟩,back⟩
  · exact written.same (fun i hi => advanceRAM.outside _ _ _ _ _ _ _ (by omega) (by omega))
  intro i loc low ptr high top
  exact (advanceRAM.outside _ _ _ _ _ _ _ high top).trans (outside i loc low ptr high top)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
