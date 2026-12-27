import WalkExecContinue
import BatchExecute

/-! Decode the descriptor lookup and execution bookkeeping following
  an accepted ID. Both the walk frame and a resumed BATCH use the
  table installed by the same directory scan. -/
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

structure Selection (v : Registers) (m : RAM) (b arity : UInt8) : Prop where
  table : readLE m 8 (v 2+9760) = v 2+24
  inputs : readLE m 1 (row v b.toNat+26) = arity.toNat

theorem Visitor.arityFields (visit : Visitor v w) (entry : DequeCaller domain v caller pc)
    (fields : Selection v m b arity) :
    Batch.Arity domain w m (poolBase v) (v 2+24) b arity := by
  have := entry.low
  have := entry.top
  have := entry.fits 2
  have := visit.stack
  have := visit.reader
  have := b.toNat_lt
  unfold poolBase
  refine ⟨⟨by omega, ?_, .inr (by omega), .inl (by omega)⟩, fields.table,
    ⟨by omega, ?_, .inr (by omega), .inl (by omega)⟩, fields.inputs⟩
  all_goals exact fun k lo hi => entry.stack k (by omega) (by omega)

theorem Visitor.receipt (visit : Visitor v w) (entry : DequeCaller domain v caller pc)
    (budget : ExecBudget v m work calls) : Batch.Receipt domain w m work calls := by
  have := entry.top
  have := entry.machine
  have := entry.room
  have := entry.high
  have := visit.machine
  have := visit.stack
  have := visit.reader
  have region (i : Nat) (small : i ≤ 24) : Batch.Field domain w 4 (w 10 + i) := by
    exact ⟨by omega, fun k lo hi => entry.mapped k (by omega) (by omega),
      .inr (by omega), .inr (by omega)⟩
  refine ⟨region 20 (by decide), ?_, fun _ =>
    ⟨region 16 (by decide), region 24 (by decide), ?_, ?_⟩⟩
  · rw [visit.machine]; exact budget.balance
  · rw [visit.machine]; exact budget.spent
  rw [visit.machine]; exact budget.dispatched

theorem Visitor.returns (visit : Visitor v w) (entry : DequeCaller domain v caller pc) :
    Batch.Returns domain w m (poolBase v) (row v b.toNat) (readLE m 2 (row v b.toNat+24)) := by
  have := entry.low
  have := entry.top
  have := entry.fits 2
  have := visit.stack
  have := visit.reader
  have := b.toNat_lt
  unfold row poolBase
  exact ⟨⟨by omega, fun k lo hi => entry.stack k (by omega) (by omega),
    .inr (by omega), .inl (by omega)⟩, rfl, by omega, .inr (by omega)⟩

theorem Visitor.select (visit : Visitor v w) (entry : DequeCaller domain v caller pc)
    (space : v 2 ≤ w 2+112)
    (code : Batch.Execute (loadLinked text 0) l) (image : Link.Image text)
    (active : Batch.Active domain w backPC (poolBase v) t m) (id : t 10 = b.toNat)
    (hit : Link.AtPC text domain s fuel (l.start+14) t m)
    (fields : Selection v m b arity) (budget : ExecBudget v m work calls) :
    Batch.Executed text domain s l w backPC (poolBase v) (fuel+4) m (row v b.toNat)
      arity work calls (readLE m 2 (row v b.toNat+24)) := by
  have data := visit.arityFields entry fields
  have := data.field.fits
  obtain ⟨_, next, pointer, step⟩ := code.scan.lookup image hit id active data.pointer
    data.tablePtr (by omega)
  have := entry.low
  have := entry.top
  have := entry.machine
  have := entry.high
  have := visit.stack
  have := visit.machine
  have := b.toNat_lt
  refine code.indexed image next pointer step visit.mode ?_ data.field data.value
    ⟨fun _ => visit.receipt entry budget, fun _ _ => .inl (by unfold row; omega),
      fun _ => visit.returns entry, fun _ => .inl (by unfold row poolBase; omega)⟩ (fun _ _ _ => rfl)
  unfold Batch.base
  exact fun k lo hi => entry.stack k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
