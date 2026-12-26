import Zstd.Paged.AdvanceCall

/-! The callback runs after the position store. Resume from any
    admissible host return, including clobbered volatile registers. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {v w u : Registers} {m a : RAM}
  {pos n start send out len target fuel : Nat} {s : Cpu}

theorem AdvanceCode.invoke (c : AdvanceCode code start send out len)
    (hit : Link.AtPC text domain s fuel send v (o.after m pos n))
    (h : Fragment domain o m pos n) (r : Sending o w v out pos n)
    (enabled : o.visit ≠ 0) (endPage : due o.size (pos+n)) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n (send+9)) s := by
  obtain ⟨target,handler⟩ := h.visit enabled
  obtain ⟨pMap,pAddr,pVal⟩ := h.read 152 8 (by decide) (by decide) (by decide)
  obtain ⟨aMap,aAddr,aVal⟩ := h.read 168 8 (by decide) (by decide) (by decide)
  have aligned : jalrTarget o.visit 0 = o.visit := by
    apply target_aligned
    · rw [← h.stored.visit]
      exact read_fits _ 8 _
    rw [handler]
    unfold address origin
    omega
  let t := callback o v pos (send+9)
  have arrived : Link.AtPC text domain s (fuel+9) target t (o.after m pos n) := by
    apply hit.then_segment verifier_image (by decide)
    change Link.Reaches domain (runSegment code rv _ _ _) _ _
    rw [c.notify,r.ptr,pAddr,aAddr]
    refine Link.Reaches.load pMap (pVal.trans h.pointer)
      (Link.Reaches.load aMap (aVal.trans h.stored.arg) ?_)
    rw [r.visitor,aligned,handler,dispatch_zero]
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨off,page,count,same⟩ := r.args h (send+9)
  have valid : PageCall domain o.visit o.arg t target (send+9) := by
    refine ⟨handler,rfl,rfl,?_,?_,?_,?_,?_⟩
    all_goals unfold t
    · rw [off]; omega
    · rw [count]; have := h.live; omega
    · rw [count]; exact h.room
    · rw [page,count]; exact h.endPtr
    rw [page,count]; exact h.mapped
  refine .call arrived valid ?_
  intro back u ready ram restored
  refine .done ⟨?_,u,fun i ne quiet => (restored i ne quiet).trans (same i ne quiet),
    .inl ⟨ready,ram⟩⟩
  unfold t
  rw [deliveries,if_pos ⟨enabled,endPage⟩,r.snapshot_eq h]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
