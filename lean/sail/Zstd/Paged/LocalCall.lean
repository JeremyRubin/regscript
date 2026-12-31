import Zstd.Paged.LocalVerifier
import Zstd.Paged.AdvanceNotify

/-! The local path makes an indirect tail call. The link belongs to
    compressed_block, so no new return address is installed. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {v w u : Registers} {m a : RAM}
  {pos n start send out len target fuel : Nat} {s : Cpu}

variable {pc : Nat}

structure Local (o : Output) (w t : Registers) (pos n pc : Nat) : Prop where
  keep : Preserved w t
  link : t 1 = address pc
  ptr : t 10 = o.ptr
  old : t 12 = pos
  stop : t 11 = pos+n
  visitor : t 6 = o.visit

private theorem Local.notice (r : Local o w v pos n pc) :
    Notice o w (localArgs rv v (o.page (pos/2048)) o.arg) pos n pc := by
  refine ⟨r.link,rfl,?_,rfl,?_,?_⟩
  · simp [localArgs,put,r.old,widen,pageStart]
  · simp [localArgs,put,r.old,r.stop,widen,pageStart]
  intro i _ quiet
  have free : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 := by
    simp [volatile] at quiet
    omega
  simp [localArgs,put,free,r.keep i quiet]

theorem Local.invoke (r : Local o w v pos n pc)
    (hit : Link.AtPC text domain s fuel (ZstdPC.advance+9) v (o.after m pos n))
    (h : Fragment domain o m pos n) (enabled : o.visit ≠ 0) (endPage : due o.size (pos+n)) :
    ThroughPages domain o.visit o.arg (Advanced domain o w m pos n pc) s := by
  have actual := zstd_local_advance.notify rv v
  rw [r.ptr,r.visitor] at actual
  exact h.notify hit enabled endPage (localArgs rv v) actual r.notice

theorem Local.branch (r : Local o w v pos n pc) (x : Nat) :
    Local o w (put v 13 x) pos n pc :=
  ⟨r.keep.trans (Preserved.put_reg _ 13 _ rfl),r.link,r.ptr,r.old,r.stop,r.visitor⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
