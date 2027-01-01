import WalkExecDirectGuard
import WalkExecDirectReturn

/-! The ID read below rs_walk_step writes neither set of caller spills.
  Link both the forbidden RESTORE exit and the ordinary read to
  the same execution state as the header dispatch. -/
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

theorem DirectCall.reject (c : DirectCall v w start 0x5e)
    (hit : Link.AtPC text domain s fuel (l.start-36) w m)
    (guard : Batch.Guard (loadLinked text 0) l) (invoke : Batch.Invoke text l)
    (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs)
    (shared : SharedDepth v m cur live) (nested : fs ≠ []) :
    WalkSpills v (Batch.saved w m) m ∧ VisitWrites v (Batch.saved w m) m ∧
      Batch.CallResult text domain s w (start+277) (Batch.saved w m) false := by
  obtain ⟨fields, ok⟩ := c.guard entry shared state.stack
  have call := c.call entry state.data.pool
  obtain ⟨_, steps, ready, ram⟩ := hit
  obtain ⟨r, held, zero, _, back, done, covered⟩ :=
    guard.reject invoke.image invoke.ids invoke.pop ready ram call c.byte fields (mt ok.mp nested)
  have := c.sp
  have := call.room
  refine ⟨?_, ?_, fuel+42, r, held, zero, _, steps.append back, done, covered⟩
  · exact fun k lo => Batch.saved_outside _ _ _ (.inr (by omega)) call.room
  exact fun k lo _ => Batch.saved_outside _ _ _ (by unfold Batch.base; omega) call.room

theorem DirectCall.visit (c : DirectCall v w start b)
    (hit : Link.AtPC text domain s fuel (l.start-36) w m)
    (visit : Batch.FromEntry text l) (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs)
    (shared : SharedDepth v m cur live) (kind : IsCall b) (allowed : b = 0x5e → fs = []) :
    ∃ a back, WalkSpills v a m ∧ VisitWrites v a m ∧
      DriverState domain v a origin program count (cur.afterId program) fs ∧
      Link.Runs text fuel s back ∧
      Batch.FirstOutcome text domain back l w (start+277) (poolBase v) count a
        (Batch.onWire false count (cur.rest program)) := by
  obtain ⟨back, steps, ready, ram⟩ := hit
  have := c.sp
  have := entry.low
  have data := state.data.source state.bounds
  obtain ⟨sep, input⟩ := data.input (more := false) entry state.current (by omega) c.reader c.more
  obtain ⟨a, out, pos, keep⟩ :=
    visit ready ram (c.first entry state shared kind allowed) sep input
  unfold Batch.base at keep
  rw [c.reader] at keep pos
  have writes : VisitWrites v a m := fun k lo hi => keep k (by omega) (by omega)
  exact ⟨a, back, fun k h => keep k (by omega) (by omega), writes,
    state.afterId entry writes (writes.stack state.stack) pos, steps, out⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
