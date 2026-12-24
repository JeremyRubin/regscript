import WalkExecStackBounds
import WalkExecReserved
import WalkExecCallHeader

/-! Advance the active cursor across a complete reserved effect.
  Keep all machine state outside the work and dispatch counters,
  and stop at the return driver with all suspended calls intact. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count first len : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {l : Site} {live peak : RoutineDepth.Frames}
variable {w t r u : Registers} {a : RAM} {kind : UInt8} {bs : List UInt8}
  {policy take fuel : Nat}
variable {x : UInt8} {length pos : Nat}

def ReadStep (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-writerDepth ∨ v 2 ≤ k) → (k < v 2+10104 ∨ v 2+10112 ≤ k) →
    (k < v 10+16 ∨ v 10+28 ≤ k) → a k = m k

theorem ReadStep.stream (same : ReadStep v a m) (entry : DequeCaller domain v caller pc)
    (counters : StreamCounters v m length pos) : StreamCounters v a length pos := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact counters.keep (fun k lo hi => same k (by omega) (by omega) (by omega))

theorem ReadStep.table (same : ReadStep v a m) (entry : DequeCaller domain v caller pc) :
    TableIntact v a m := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun k h => same k (by omega) (by omega) (by omega)

theorem AtWalk.reserved
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (headers : Headers text bytes addr start) (layout : Layout text start l)
    (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (driver : DriverCode text site start l)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (head : cur.rest program = b::x::bs) (op : IsReserved b) (funded : work.remaining.toNat ≠ 0) :
    ∃ a, ReadStep v a m ∧ AtLoop text domain s v caller pc a site owner ∧
      ExecutionState domain v a (caller 11) program count addr bytes (Batch.unitCost work)
        (calls+1) ((cur.afterId program).afterId program) fs := by
  obtain ⟨_, w, step, _, _⟩ :=
    walk.instruction headers entry head (effectPending op.handled) funded
  obtain ⟨a, writes, status, state⟩ := step.reserved layout code handler entry space op
    (Suspended.rest_after head)
  refine ⟨a, ?_, status.more driver.status driver.image, state⟩
  have header := (step.call.consume step.args entry walk.2.driver head).1
  intro k local_ cursor fee
  exact (writes k (by omega) cursor).trans
    ((Batch.update_outside _ _ _ _ k (by rw [step.call.machine]; exact fee)).trans
      (header k (by omega) cursor))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
