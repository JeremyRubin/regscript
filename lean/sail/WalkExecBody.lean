import WalkExecUnread
import WalkExecComplete
import WalkExecCallee
import WalkLoopBudget

/-! Connect the end of a callee to the driver's next action. It may
  restore several callers or read the next BATCH ID. Preserve the
  machine state needed at the resulting program point. -/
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
variable {z : RAM} {n : Nat} {next : Next}

def AtNext (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (program : List UInt8)
    (count addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32)
    (live : RoutineDepth.Frames) (next : Next) :=
  ∃ a, TableIntact v a m ∧ KeepsStream v a m ∧ SharedDepth v a next.current live ∧
    ExecutionState domain v a (caller 11) program count addr bytes work calls
      next.current next.stack ∧
    match next.route with
    | .walk => FirstExec text domain s v caller pc a site start owner
    | .routine id => VisitOutcome text domain s v caller pc a site owner l count (.routine id)
    | .invalid => ThroughFree text domain s v caller pc a site owner false

theorem Driven.resume
    (out : Driven text domain s v caller pc a site start owner l (caller 11) program count next)
    (entry : DequeCaller domain v caller pc)
    (state : ExecutionState domain v a (caller 11) program count addr bytes work calls cur fs)
    (shared : SharedDepth v a cur live) (table : TableIntact v a m) (kept : KeepsStream v a m) :
    AtNext text domain s v caller pc m site start owner l program count addr bytes work calls
      live next := by
  obtain ⟨z, writes, current, result⟩ := out
  exact ⟨z, writes.table.trans table, fun {_ _} h => writes.stream entry (kept h),
    writes.control shared state.driver.depth current.depth, state.driven entry writes current, result⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
