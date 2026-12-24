import WalkExecVisitCharge

/-! Run an entire zero-argument continuation from the checked ID
  through the debit and callee admission to the next driver route. -/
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

def VisitedNullary (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (origin : Nat)
    (program : List UInt8) (count : Nat) (cur : Suspended) (fs : List Suspended)
    (work : Work) (calls : UInt32) (live peak : RoutineDepth.Frames) (first len : Nat) :=
  if work.remaining.toNat = 0 then
    debit 1 work = some (false, work) ∧
      ThroughFree text domain s v caller pc m site owner false
  else
    debit 1 work = some (true, Batch.unitCost work) ∧
    ∃ w, let a := Batch.update w m (Batch.unitCost work) (calls+1)
      BatchCall v w site ∧ ExecBudget v a (Batch.unitCost work) (calls+1) ∧
        Continued text domain s v w caller pc a site start owner l origin program count
          cur fs live peak first len

theorem VisitOutcome.nullary
    (out : VisitOutcome text domain s v caller pc m site owner l count (.routine b))
    (code : DriverCode text site start l) (execute : Batch.Execute (loadLinked text 0) l)
    (invoke : Batch.Invoke text l) (entry : DequeCaller domain v caller pc)
    (state : ExecutionState domain v m origin program count addr bytes work calls cur fs)
    (fields : Selection v m b 0) (shared : SharedDepth v m cur live)
    (target : Callee v m origin program count b.toNat first len peak) :
    VisitedNullary text domain s v caller pc m site start owner l origin program count
      cur fs work calls live peak first len := by
  have charged := out.charge code execute entry fields state.budget
  unfold VisitDebit at charged
  unfold VisitedNullary
  split
  · rename_i empty
    rw [if_pos empty] at charged
    exact charged
  rename_i funded
  rw [if_neg funded] at charged
  obtain ⟨paid, w, _, c, args⟩ := charged
  obtain ⟨same, next⟩ := state.charged entry c.call.machine
  obtain ⟨_, hit⟩ := argumentsEmpty args
  have result := c.visitor.invoke entry invoke hit next.driver
    (same.control entry shared) (same.target entry target)
  exact ⟨paid, w, c.call, next.budget, c.resume code entry result⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
