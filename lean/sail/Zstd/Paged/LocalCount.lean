import Zstd.Paged.LocalCall

/-! The helper writes the same advanced position as the inlined
    paths. Both return paths resume at the sequence countdown. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {v w u : Registers} {m a : RAM}
  {pos n start send out len target fuel : Nat} {s : Cpu}

variable {pc : Nat}

theorem localCount (hit : Link.AtPC text domain s fuel ZstdPC.advance w m)
    (h : Fragment domain o m pos n) (ptr : w 10 = o.ptr) (count : w 11 = n)
    (link : w 1 = address pc) :
    ∃ v, Local o w v pos n pc ∧ Link.AtPC text domain s (fuel+5)
      (if o.visit = 0 then ZstdPC.advance+18 else ZstdPC.advance+5) v (o.after m pos n) := by
  let v := Block.advanceRegs rv w pos o.visit
  have := h.small
  have prev : v 12 = pos := if_pos (by omega : pos < 2^31)
  have stop : v 11 = pos+n := by
    change addw (v 12) (w 11) = _
    rw [prev,count,addw,Nat.mod_eq_of_lt (by omega : pos+n < 2^32),sx,if_pos h.small]
  have low : rv.low (v 11) = pos+n := by
    rw [stop]
    exact Nat.mod_eq_of_lt (by omega)
  have same : Preserved w v := by
    intro i quiet
    have free : i ≠ 12 ∧ i ≠ 11 ∧ i ≠ 6 := by simp [volatile] at quiet; omega
    simp [v,Block.advanceRegs,put,free]
  have := h.layout.recordTop
  have pMap : Mapped domain 4 (o.ptr+8) :=
    fun i lo hi => h.layout.record i (by omega) (by omega)
  obtain ⟨vMap,vAddr,_⟩ := h.read 160 8 (by decide) (by decide) (by decide)
  refine ⟨v,⟨same,link,ptr,prev,stop,rfl⟩,?_⟩
  apply hit.then_segment verifier_image (by decide)
  change Link.Reaches domain (runSegment code rv _ _ _) _ _
  rw [zstd_sequence_advance.update,ptr,vAddr,
    show rv.plus o.ptr 8 = o.ptr+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load pMap h.position (Link.Reaches.load vMap h.stored.visit ?_)
  dsimp only
  refine Link.Reaches.store low ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Local.silent (r : Local o w v pos n pc)
    (hit : Link.AtPC text domain s fuel (ZstdPC.advance+18) v (o.after m pos n))
    (quiet : ¬(o.visit ≠ 0 ∧ due o.size (pos+n))) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n pc) s := by
  have ret := zstd_sequence_advance.ret rv v
  have fit : address pc < 2^64 := by
    obtain ⟨_,_,ready,_⟩ := hit
    obtain ⟨word,eq,_⟩ := ready.gprs ⟨0,by decide⟩
    rw [← r.link]
    exact (show word.toNat = v 1 from eq) ▸ word.isLt
  rw [r.link,target_aligned fit (by unfold address origin; omega),dispatch_zero] at ret
  exact .done ⟨by rw [deliveries,if_neg quiet],v,fun i _ ok => r.keep i ok,
    .inr ⟨_,hit.then_tail verifier_image (by decide) ret⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
