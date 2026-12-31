import Zstd.Paged.LocalCount

/-! The final partial page and a full page take a single tail-call
    branch. For all other fragments the helper returns normally. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {v w u : Registers} {m a : RAM}
  {pos n start send out len target fuel : Nat} {s : Cpu}

variable {pc : Nat}

private theorem Local.partialPage (r : Local o w v pos n pc)
    (hit : Link.AtPC text domain s fuel (ZstdPC.advance+7) v (o.after m pos n))
    (h : Fragment domain o m pos n)
    (enabled : o.visit ≠ 0) (partialEnd : (pos+n)%2048 ≠ 0) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n pc) s := by
  obtain ⟨sizeMap,addr,val⟩ := h.read 12 4 (by decide) (by decide) (by decide)
  have low : rv.signed 32 o.size = o.size := if_pos (by have := h.layout.limit; omega)
  have path : Link.AtPC text domain s (fuel+2)
      (if pos+n ≠ o.size then ZstdPC.advance+18 else ZstdPC.advance+9) (put v 13 o.size) (o.after m pos n) := by
    apply hit.then_segment verifier_image (by decide)
    change Link.Reaches domain (runSegment code rv _ _ _) _ _
    rw [zstd_local_advance.full,r.ptr,addr]
    refine Link.Reaches.load sizeMap (val.trans h.stored.size) ?_
    dsimp only
    rw [low,r.stop,show put v 13 o.size 13 = o.size from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  split at path
  · rename_i more
    exact (r.branch _).silent path (fun req => req.2.elim partialEnd more)
  exact (r.branch _).invoke path h enabled (.inr (by omega))

theorem localAdvance (hit : Link.AtPC text domain s fuel ZstdPC.advance w m)
    (h : Fragment domain o m pos n) (ptr : w 10 = o.ptr) (count : w 11 = n)
    (link : w 1 = address pc) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n pc) s := by
  obtain ⟨v,r,next⟩ := localCount hit h ptr count link
  split at next
  · rename_i none
    exact r.silent next (fun req => req.1 none)
  rename_i enabled
  have branch := zstd_local_advance.page rv v
  have bits : rv.mask (pos+n) 2047 = (pos+n)%2048 := Nat.and_two_pow_sub_one_eq_mod _ 11
  rw [r.stop,bits] at branch
  dsimp only at branch
  rw [show put v 13 ((pos+n)%2048) 13 = (pos+n)%2048 from rfl] at branch
  split at branch
  · rename_i full
    exact (r.branch _).invoke (next.then_tail verifier_image (by decide) branch) h
      enabled (.inl full)
  rename_i more
  exact (r.branch _).partialPage (next.then_tail verifier_image (by decide) branch) h
    enabled more

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
