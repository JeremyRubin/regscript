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

theorem Fragment.notify {pc : Nat}
    (h : Fragment domain o m pos n)
    (hit : Link.AtPC text domain s fuel send v (o.after m pos n))
    (enabled : o.visit ≠ 0) (endPage : due o.size (pos+n))
    (regs : Nat → Nat → Registers)
    (path : runSegment code rv 9 send v =
      .read 8 (rv.plus o.ptr 152) fun page =>
      .read 8 (rv.plus o.ptr 168) fun arg =>
        dispatch code.length (jalrTarget o.visit 0) (regs page arg) (runSegment code rv 0))
    (r : Notice o w (regs (o.page (pos/2048)) o.arg) pos n pc) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n pc) s := by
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
  let t := regs (o.page (pos/2048)) o.arg
  have arrived : Link.AtPC text domain s (fuel+9) target t (o.after m pos n) := by
    apply hit.then_segment verifier_image (by decide)
    change Link.Reaches domain (runSegment code rv _ _ _) _ _
    rw [path,pAddr,aAddr]
    refine Link.Reaches.load pMap (pVal.trans h.pointer)
      (Link.Reaches.load aMap (aVal.trans h.stored.arg) ?_)
    rw [aligned,handler,dispatch_zero]
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨off,count⟩ := r.values h
  have valid : PageCall domain o.visit o.arg t target pc := by
    refine ⟨handler,r.link,r.context,?_,?_,?_,?_,?_⟩
    all_goals unfold t
    · rw [off]; omega
    · rw [count]; have := h.live; omega
    · rw [count]; exact h.room
    · rw [r.page,count]; exact h.endPtr
    rw [r.page,count]; exact h.mapped
  refine .call arrived valid ?_
  intro back u ready ram restored
  refine .done ⟨?_,u,fun i ne quiet => (restored i ne quiet).trans (r.keep i ne quiet),
    .inl ⟨ready,ram⟩⟩
  unfold t
  rw [deliveries,if_pos ⟨enabled,endPage⟩,r.snapshot_eq h]

private theorem Sending.notice (r : Sending o w v out pos n) (pc : Nat) :
    Notice o w (put (pageRegs rv v (o.page (pos/2048)) o.arg) 1 (address pc)) pos n pc := by
  refine ⟨rfl,rfl,?_,rfl,?_,?_⟩
  · simp [pageRegs,put,r.old,widen,pageStart]
  · simp [pageRegs,put,r.old,r.stop,widen,pageStart]
  intro i ne quiet
  have free : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 15 := by
    simp [volatile] at quiet
    omega
  simp [pageRegs,put,ne,free,r.keep i quiet]

theorem AdvanceCode.invoke (c : AdvanceCode code start send out len)
    (hit : Link.AtPC text domain s fuel send v (o.after m pos n))
    (h : Fragment domain o m pos n) (r : Sending o w v out pos n)
    (enabled : o.visit ≠ 0) (endPage : due o.size (pos+n)) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n (send+9)) s := by
  have actual := c.notify rv v
  rw [r.ptr,r.visitor] at actual
  exact h.notify hit enabled endPage
    (fun page arg => put (pageRegs rv v page arg) 1 (address (send+9))) actual (r.notice _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
