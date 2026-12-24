import WalkExecRegisterWrite

/-! Neither the two ULEB calls, the literal span read nor the budget
  debit can change the visible register contents. -/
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

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {file : Register → Bytes} {i j src : Nat} {flag : Bool}

theorem RegisterView.parsed (view : RegisterView v m workspace width file)
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (parsed : VisitWrites v a m) (next : Work) :
    RegisterView v (receipt w a next) workspace width file := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := visit.machine
  have := space.machine
  have away := space.away
  unfold OutsideWrite at away
  apply view.keep
  intro k region
  exact (receipt_outside _ _ _ _ (by omega)).trans (parsed k (by omega) (by omega))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
