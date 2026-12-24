import WalkExecControl
import WalkExecVisitRun

/-! Continue a WALK_MORE result across any number of finished
  callees into a nullary record of the enclosing BATCH. Obtain
  its entry checks from the directory before arena setup. -/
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
variable {cost : Nat} {defs : List ReleaseControl.Routine}
  {defn : ReleaseControl.Routine} {wire : List UInt8} {next : Next}

theorem Driven.nullary
    (run : Driven text domain s v caller pc m site start owner l origin program
      dir.routines.length next)
    (code : DriverCode text site start l) (execute : Batch.Execute (loadLinked text 0) l)
    (invoke : Batch.Invoke text l) (entry : DequeCaller domain v caller pc)
    (state : ExecutionState domain v m origin program dir.routines.length addr bytes work calls cur fs)
    (shared : SharedDepth v m cur live)
    (data : RuntimeDirectory domain v z program origin addr bytes dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (recorded : Recorded v 0 z defs)
    (table : TableIntact v m z) (route : next.route = .routine b)
    (inputs : (ReleaseControl.arities dir)[b.toNat]? = some 0)
    (body : (dir.starts.2.zip dir.routines)[b.toNat]? = some (first,wire))
    (summary : defs[b.toNat]? = some defn) :
    ∃ a, DriverWrites v a m ∧
      VisitedNullary text domain s v caller pc a site start owner l origin program
        dir.routines.length next.current next.stack work calls live defn.peak first wire.length := by
  obtain ⟨a, writes, driver, result⟩ := run
  rw [route] at result
  obtain ⟨fields, target⟩ := data.routine parsed recorded (writes.table.trans table)
    inputs body summary
  have charged := state.driven entry writes driver
  have depth := writes.control shared state.driver.depth driver.depth
  exact ⟨a, writes, VisitOutcome.nullary result code execute invoke entry charged fields depth target⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
