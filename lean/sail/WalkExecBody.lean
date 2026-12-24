import WalkExecReservedList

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

theorem Entered.reserved
    (run : Entered text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live peak b first len)
    (headers : Headers text bytes addr start) (layout : Layout text start l)
    (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (driver : DriverCode text site start l)
    (finish : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (wire : (calleeReader cur first len).rest program = bs)
    (ops : ReservedList bs n) (positive : 0 < len) :
    if Batch.admitted fs.length count live peak ∧ n ≤ work.remaining.toNat then
      AtNext text domain s v caller pc m site start owner l program count addr bytes
        (bodyCost work n) (calls+n.toUInt32) live
        (drive program count ({cur with batch := decide (b = 0x5d)}::fs)
        {calleeReader cur first len with pos := len})
    else ∃ a, ThroughFree text domain s v caller pc a site owner false := by
  by_cases admitted : Batch.admitted fs.length count live peak
  · obtain ⟨a, table, kept, shared, walk⟩ := run.walk entry positive admitted
    have size := walk.2.driver.unread
    rw [wire, ops.size] at size
    change 2*n = len-0 at size
    have body := walk.reservedRange headers layout code handler driver finish debitCode entry
      space wire ops (by omega)
    simp only [admitted, true_and]
    split
    · rename_i funded
      rw [if_pos funded] at body
      obtain ⟨z, same, loop, state⟩ := body
      exact (loop.run driver entry state.driver).resume entry state (same.control entry shared rfl)
        ((same.table entry).trans table) (fun {_ _} h => same.stream entry (kept h))
    rename_i failed
    rw [if_neg failed] at body
    exact body
  rw [if_neg (fun h => admitted h.1)]
  rw [Entered, if_neg admitted] at run
  exact ⟨m, run⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
