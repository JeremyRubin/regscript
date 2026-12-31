import Zstd.Paged.LiteralNext
import Zstd.Huffman.EmitAdvancePartMemory

/-! Refuse trailing bits on a complete stream. For a partial stream
    the quota is still positive, so the index remains unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Emit (Cursor advanceRAM nextAvailable)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

private theorem checkEnd (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+186) u m)
    (cur : Cursor domain m (u 9) idx total segment 0 left)
    (src : u 13 = u 9+16 * idx) :
    Link.AtPC Verifier.text domain s (fuel+2)
      (if left ≠ 0 then ZstdPC.emit+347 else ZstdPC.emit+188) (put u 13 left) m := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_advance
  have := cur.valid
  have := cur.small
  have := cur.fits
  apply hit.then_segment verifier_image (by decide)
  rw [code.exactEnd,src,
    show rv.plus (u 9+16 * idx) 24 = u 9+16 * idx+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => cur.mapped i (by omega) (by omega)) cur.residual ?_
  rw [show rv.signed 32 left = left from if_pos (by omega)]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem boundary (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+185) u m)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (src : u 13 = u 9+16 * idx) (avail : u 14 = available) :
    if available = 0 ∧ left ≠ 0 then
      ∃ k v, SelectKept u v ∧ Link.AtPC Verifier.text domain s k (ZstdPC.emit+347) v m
    else
      ∃ k v, SelectKept u v ∧ v 14 = (if available = 0 then min segment total else available) ∧
        Link.AtPC Verifier.text domain s k (ZstdPC.emit+96) v
          (advanceRAM m (u 9) idx total segment available) := by
  have branch := zstd_paged_literal_advance.someLeft rv u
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
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+184) u m)
    (cur : Cursor domain m (u 9) idx total segment available left) :
    Link.AtPC Verifier.text domain s (fuel+1) (ZstdPC.emit+185) (put u 14 available) m := by
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_advance
  have := cur.symbols
  have := cur.bound
  have := cur.fits
  apply hit.then_segment verifier_image (by decide)
  rw [code.available,cur.toDescriptor.addr 88 (by decide)]
  refine Link.Reaches.load (cur.toDescriptor.slot 88 (by decide)) cur.capacity ?_
  rw [show rv.signed 32 available = available from if_pos (by omega)]
  exact Link.Reaches.tail _ _ _ _

theorem advance (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+184) u m)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (src : u 13 = u 9+16 * idx) (count : u 12 ≤ u 11) (small : u 11 < 2^31) :
    if available = 0 ∧ left ≠ 0 then
      ∃ k v, Preserved u v ∧ Link.AtPC Verifier.text domain s k (ZstdPC.emit+347) v m
    else
      ∃ k v, Preserved u v ∧ v 10 = u 10 ∧ v 11 = u 11-u 12 ∧
        v 14 = nextAvailable total segment available ∧
        Link.AtPC Verifier.text domain s k (if u 11 = u 12 then ZstdPC.emit+206 else ZstdPC.emit+98) v
          (advanceRAM m (u 9) idx total segment available) := by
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
  have code : AdvanceCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_advance
  have branch := code.more rv r
  dsimp only at branch
  rw [regs 11 (by decide),regs 12 (by decide),Block.wordDifference count small] at branch
  have held : Preserved u (put r 11 (u 11-u 12)) :=
    fun i hi => (Preserved.put_reg r 11 (u 11-u 12) rfl i hi).trans (regs.held i hi)
  refine ⟨j+2,_,held,regs 10 (by decide),rfl,avail,?_⟩
  rw [show put r 11 (u 11-u 12) 11 = u 11-u 12 from rfl] at branch
  split <;> rename_i equal
  · rw [if_pos (by omega)] at branch
    exact more.then_tail verifier_image (by decide) branch
  rw [if_neg (by omega)] at branch
  exact more.then_tail verifier_image (by decide) branch

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
