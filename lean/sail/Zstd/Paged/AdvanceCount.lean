import Zstd.Paged.AdvanceNotify

/-! Both branches first commit the new position. The branch on the
    visitor pointer dominates the two end-of-page tests. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {v w u : Registers} {m a : RAM}
  {pos n start send out len target fuel : Nat} {s : Cpu}

theorem AdvanceCode.count (c : AdvanceCode code start send out len)
    (hit : Resume domain s start w m) (h : Fragment domain o m pos n)
    (ptr : w out = o.ptr) (count : w len = n) (reg : 18 ≤ out) :
    ∃ fuel v, Sending o w v out pos n ∧ Link.AtPC text domain s fuel
      (if o.visit = 0 then send+9 else start+5) v (o.after m pos n) := by
  let v := countRegs rv w len pos o.visit
  have := h.small
  have prev : v 10 = pos := if_pos (by omega : pos < 2^31)
  have stop : v 11 = pos+n := by
    change addw (v 10) (w len) = _
    rw [prev,count,addw,Nat.mod_eq_of_lt (by omega : pos+n < 2^32),sx,if_pos h.small]
  have low : rv.low (v 11) = pos+n := by
    rw [stop]
    exact Nat.mod_eq_of_lt (by omega)
  have same : Preserved w v := by
    intro i quiet
    have free : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 14 := by simp [volatile] at quiet; omega
    simp [v,countRegs,put,free]
  have outPtr : v out = o.ptr := by
    simp [v,countRegs,put,show out ≠ 10 by omega,show out ≠ 11 by omega,show out ≠ 14 by omega,ptr]
  have := h.layout.recordTop
  have pMap : Mapped domain 4 (o.ptr+8) :=
    fun i lo hi => h.layout.record i (by omega) (by omega)
  obtain ⟨vMap,vAddr,_⟩ := h.read 160 8 (by decide) (by decide) (by decide)
  have path : ∃ k, Link.AtPC text domain s k (if o.visit = 0 then send+9 else start+5)
      v (o.after m pos n) := by
    apply hit.then_segment (k := 5) (by decide)
    rw [c.update,ptr,vAddr,show rv.plus o.ptr 8 = o.ptr+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load pMap h.position (Link.Reaches.load vMap h.stored.visit ?_)
    dsimp only
    refine Link.Reaches.store low ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  obtain ⟨k,done⟩ := path
  exact ⟨k,v,⟨same,outPtr,prev,stop,rfl⟩,done⟩

theorem Sending.branch (r : Sending o w v out pos n) (reg : 18 ≤ out) (x : Nat) :
    Sending o w (put v 12 x) out pos n :=
  ⟨r.keep.trans (Preserved.put_reg _ 12 _ rfl),by rw [put,if_neg (by omega),r.ptr],
    r.old,r.stop,r.visitor⟩

theorem Sending.silent (r : Sending o w v out pos n)
    (hit : Link.AtPC text domain s fuel (send+9) v (o.after m pos n))
    (quiet : ¬(o.visit ≠ 0 ∧ due o.size (pos+n))) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n (send+9)) s :=
  .done ⟨by rw [deliveries,if_neg quiet],v,fun i _ ok => r.keep i ok,.inr ⟨_,hit⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
