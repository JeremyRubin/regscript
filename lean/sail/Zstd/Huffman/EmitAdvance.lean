import Zstd.Huffman.EmitAdvanceNext

/-! Successful partial reads retain the cursor. Finishing a stream
    requires its residual bit budget to be exactly zero. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}

private theorem checkEnd (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+337) u m)
    (cur : Cursor domain m (u 9) idx total segment 0 left)
    (src : u 16 = u 9+16 * idx) :
    Link.AtPC Verifier.text domain s (fuel+2)
      (if left ≠ 0 then ZstdPC.emit+347 else ZstdPC.emit+339) (put u 16 left) m := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_advance
  have := cur.valid
  have := cur.small
  have := cur.fits
  apply hit.then_segment verifier_image (by decide)
  rw [code.exactEnd,src,
    show rv.plus (u 9+16 * idx) 24 = u 9+16 * idx+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => cur.mapped i (by omega) (by omega)) cur.residual ?_
  rw [show rv.signed 32 left = left from if_pos (by omega)]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem boundary (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+336) u m)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (src : u 16 = u 9+16 * idx) (avail : u 5 = available) :
    if available = 0 ∧ left ≠ 0 then
      ∃ k v, SelectKept u v ∧ Link.AtPC Verifier.text domain s k (ZstdPC.emit+347) v m
    else
      ∃ k v, SelectKept u v ∧ v 5 = (if available = 0 then min segment total else available) ∧
        Link.AtPC Verifier.text domain s k (ZstdPC.emit+245) v
          (advanceRAM m (u 9) idx total segment available) := by
  have branch := zstd_emit_advance.someLeft rv u
  rw [avail] at branch
  by_cases empty : available = 0
  · clear avail
    subst available
    rw [if_neg (by simp)] at branch
    have checked := checkEnd (hit.then_tail verifier_image (by decide) branch) cur src
    have same : SelectKept u (put u 16 left) := by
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
    (hit : Link.AtPC Verifier.text domain s fuel (if u 15 = 0 then ZstdPC.emit+336 else ZstdPC.emit+335) u m)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (empty : u 15 = 0 → u 5 = available) :
    ∃ k v, (∀ i, i ≠ 5 → v i = u i) ∧ v 5 = available ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+336) v m := by
  split at hit <;> rename_i test
  · exact ⟨_,u,fun _ _ => rfl,empty test,hit⟩
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_advance
  have := cur.symbols
  have := cur.bound
  refine ⟨fuel+1,put u 5 available,fun i ne => if_neg ne,rfl,?_⟩
  apply hit.then_segment verifier_image (by decide)
  rw [code.available,cur.toDescriptor.addr 88 (by decide)]
  refine Link.Reaches.load (cur.toDescriptor.slot 88 (by decide)) cur.capacity ?_
  rw [show rv.signed 32 available = available from if_pos (by omega)]
  exact Link.Reaches.tail _ _ _ _

theorem advance
    (hit : Link.AtPC Verifier.text domain s fuel (if u 15 = 0 then ZstdPC.emit+336 else ZstdPC.emit+335) u m)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (src : u 16 = u 9+16 * idx) (empty : u 15 = 0 → u 5 = available)
    (count : u 15 ≤ u 8) (small : u 8 < 2^31) :
    if available = 0 ∧ left ≠ 0 then
      ∃ k v, AdvanceKept u v ∧ Link.AtPC Verifier.text domain s k (ZstdPC.emit+347) v m
    else
      ∃ k v, Advanced u v total segment available ∧
        Link.AtPC Verifier.text domain s k (if u 8 = u 15 then ZstdPC.emit+360 else ZstdPC.emit+249) v
          (advanceRAM m (u 9) idx total segment available) := by
  obtain ⟨k,v,keep,val,path⟩ := reloadAvailable hit cur empty
  have stable : SelectKept u v := by intro i hi; simp at hi; exact keep i hi.1
  have state : Cursor domain m (v 9) idx total segment available left := by
    rw [keep 9 (by decide)]
    exact cur
  have run := boundary path state (by rw [keep 16 (by decide),keep 9 (by decide),src]) val
  split at run <;> rename_i test
  · obtain ⟨j,r,same,reject⟩ := run
    rw [if_pos test]
    exact ⟨j,r,(stable.trans same).advance,reject⟩
  rw [if_neg test]
  obtain ⟨j,r,same,avail,more⟩ := run
  have regs := stable.trans same
  have remaining := regs 15 (by decide)
  have := cur.bound
  have := cur.symbols
  rw [keep 9 (by decide)] at more
  have size := regs 8 (by decide)
  obtain ⟨w,saved,n,current,flag,done⟩ := continueRun more (by omega) (by omega)
    (by rw [avail]; split <;> omega)
  rw [size,remaining] at done n
  exact ⟨_,w,⟨regs.advance.trans saved,n,current.trans avail,flag⟩,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
