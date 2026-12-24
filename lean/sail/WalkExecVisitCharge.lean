import WalkExecCharged

/-! Run a continuation from the accepted ID to the first argument
  or the call guard. Exhaustion returns through owner cleanup before
  writing the receipt or entering the callee. -/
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

variable {cur f : Suspended} {fs : List Suspended} {l : Site}
  {b arity : UInt8} {live peak : RoutineDepth.Frames}
  {first len backPC : Nat} {calls : UInt32}

def VisitDebit (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) (l : Site) (b arity : UInt8)
    (work : Work) (calls : UInt32) :=
  if work.remaining.toNat = 0 then
    debit 1 work = some (false, work) ∧
      ThroughFree text domain s v caller pc m site owner false
  else
    debit 1 work = some (true, Batch.unitCost work) ∧
    ∃ w fuel, let a := Batch.update w m (Batch.unitCost work) (calls+1)
      BatchCaller domain v w caller pc a site owner ∧
      Batch.Arguments text domain s l w (site+253) (poolBase v) fuel a (row v b.toNat) arity

theorem VisitOutcome.charge
    (out : VisitOutcome text domain s v caller pc m site owner l count (.routine b))
    (code : DriverCode text site start l) (execute : Batch.Execute (loadLinked text 0) l)
    (entry : DequeCaller domain v caller pc)
    (fields : Selection v m b arity) (budget : ExecBudget v m work calls) :
    VisitDebit text domain s v caller pc m site owner l b arity work calls := by
  obtain ⟨_, w, t, fuel, args, frame, regs, call, active, id, _, hit⟩ := out
  have c : BatchCaller domain v w caller pc m site owner := ⟨args, frame, regs, call⟩
  have := args.sp
  have executed := c.visitor.select entry (by omega) (by rw [call.kind]; decide)
    execute code.image active id hit fields budget
  rw [Batch.Executed, if_pos call.kind] at executed
  unfold VisitDebit
  split
  · rename_i empty
    rw [if_pos empty] at executed
    obtain ⟨payment, t, saved, zero, back⟩ := executed
    have result : Batch.CallResult text domain s w (site+253) m false :=
      ⟨_, _, saved, zero, back⟩
    obtain ⟨_, driver, status⟩ := c.returned result (fun _ _ _ => rfl)
    exact ⟨payment,
      driver.rejected code.batch code.image code.status code.exit (by rw [status]; decide)⟩
  rename_i enough
  rw [if_neg enough] at executed
  have same : MeterWrites v (Batch.update w m (Batch.unitCost work) (calls+1)) m :=
    fun k h => Batch.update_outside _ _ _ _ _ (by rw [call.machine]; exact h)
  exact ⟨executed.1, w, _, ⟨args, frame.keepAboveReturns
    (fun k _ hi => same.stack entry k hi), regs, call⟩, executed.2⟩

theorem argumentsEmpty
    (args : Batch.Arguments text domain s l w backPC (poolBase v) fuel m (row v b.toNat) 0) :
    ∃ t, Batch.InCall text domain s w t backPC (poolBase v) (row v b.toNat) m (l.start+97) := by
  obtain ⟨t, active, ptr, _, hit⟩ := args
  rw [if_pos (by decide)] at hit
  exact ⟨t, ⟨_, hit⟩, active, ptr⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
