import Zstd.Paged.AdvanceCount

/-! Deliver each full page once, and the final short page once.
    A null visitor takes the same countdown path with no events. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {v w u : Registers} {m a : RAM}
  {pos n start send out len target fuel : Nat} {s : Cpu}

private theorem AdvanceCode.partialPage (c : AdvanceCode code start send out len)
    (hit : Link.AtPC text domain s fuel (start+7) v (o.after m pos n))
    (h : Fragment domain o m pos n) (r : Sending o w v out pos n) (reg : 18 ≤ out)
    (enabled : o.visit ≠ 0) (partialEnd : (pos+n)%2048 ≠ 0) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n (send+9)) s := by
  obtain ⟨sizeMap,addr,val⟩ := h.read 12 4 (by decide) (by decide) (by decide)
  have low : rv.signed 32 o.size = o.size := if_pos (by have := h.layout.limit; omega)
  have path : Link.AtPC text domain s (fuel+2)
      (if pos+n = o.size then send else start+9) (put v 12 o.size) (o.after m pos n) := by
    apply hit.then_segment verifier_image (by decide)
    change Link.Reaches domain (runSegment code rv _ _ _) _ _
    rw [c.full,r.ptr,addr]
    refine Link.Reaches.load sizeMap (val.trans h.stored.size) ?_
    dsimp only
    rw [low,r.stop,show put v 12 o.size 12 = o.size from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  split at path
  · exact c.invoke path h (r.branch reg _) enabled (.inr ‹_›)
  rename_i more
  have endStep := path.then_tail verifier_image (by decide) (c.skip rv _)
  exact (r.branch reg _).silent endStep
    (fun req => req.2.elim partialEnd more)

theorem AdvanceCode.step (c : AdvanceCode code start send out len)
    (hit : Resume domain s start w m) (h : Fragment domain o m pos n)
    (ptr : w out = o.ptr) (count : w len = n) (reg : 18 ≤ out) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n (send+9)) s := by
  obtain ⟨k,v,r,next⟩ := c.count hit h ptr count reg
  split at next
  · rename_i none
    exact r.silent next (fun req => req.1 none)
  rename_i enabled
  have branch := c.page rv v
  have bits : rv.mask (pos+n) 2047 = (pos+n)%2048 := Nat.and_two_pow_sub_one_eq_mod _ 11
  rw [r.stop,bits] at branch
  dsimp only at branch
  rw [show put v 12 ((pos+n)%2048) 12 = (pos+n)%2048 from rfl] at branch
  split at branch
  · exact c.invoke (next.then_tail verifier_image (by decide) branch) h (r.branch reg _)
      enabled (.inl ‹_›)
  exact c.partialPage (next.then_tail verifier_image (by decide) branch) h (r.branch reg _)
    reg enabled ‹_›

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
