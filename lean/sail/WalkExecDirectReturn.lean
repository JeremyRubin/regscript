import WalkExecDirect

/-! Rejoin rs_walk_step after the direct visitor returns and restore
  both caller frames at the linked driver status test. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {cur f : Suspended} {fs gs : List Suspended} {l : Site}
  {b : UInt8} {bs : List UInt8} {calls : UInt32} {live : RoutineDepth.Frames}

def WalkSpills (v : Registers) (a m : RAM) :=
  ∀ k, (v 2 ≤ k+40 ∧ k < v 2 ∨ v 2+22472 ≤ k ∧ k < v 2+22576) → a k = m k

theorem WalkCaller.keep (c : WalkCaller domain v w t caller pc m site owner)
    (same : WalkSpills v a m) : WalkCaller domain v w t caller pc a site owner := by
  have := c.inner.top
  have := c.args.sp
  exact ⟨c.args, c.call, c.outer.keepAboveReturns (fun k lo hi => same k (.inr ⟨lo,hi⟩)),
    c.inner.keep (.refl _) (fun k lo hi => same k (.inl (by omega)))⟩

theorem WalkCaller.returned {ok : Bool} (c : WalkCaller domain v w t caller pc m site owner)
    (code : Layout text start l)
    (out : Batch.CallResult text domain s (callee start t) (start+288) m ok) :
    AtStatus text domain s v caller pc m site owner (stepStatus ok.toNat) := by
  obtain ⟨_, r, preserved, value, back⟩ := out
  obtain ⟨_, held, status, step⟩ := code.branch.resume code.image back preserved
  obtain ⟨_, saved, result, hit⟩ := c.inner.finish code.pop code.image step held (fun _ _ _ => rfl)
  have same : Restores w _ := fun i _ quiet => saved i quiet
  rw [value] at status
  exact ⟨_, _, hit, c.args.restored same hit, c.outer.steady (.ofRestores same),
    c.call.toExecRegs.after same, result.trans status⟩

theorem MeterWrites.spills (same : MeterWrites v a m) (entry : DequeCaller domain v caller pc) :
    WalkSpills v a m := fun k h => same.stack entry k (by omega)

theorem pushRAM.walkSpills (reader : w 11 = v 2+10088) (small : n < 255) :
    WalkSpills v (pushRAM v w m n cur p size) m := by
  have := returnAddress.bound (v := v) small
  exact fun k h => pushRAM.keep reader (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
