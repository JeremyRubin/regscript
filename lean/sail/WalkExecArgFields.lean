import WalkExecArgWrites

/-! The machine pointer, pool, shadow pointer, cell width, descriptor
  and dispatch count all survive the argument loop. Only the two
  budget words in the machine can change. -/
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

theorem ArgWrites.machineByte (writes : ArgWrites v w workspace width a m)
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (k : Nat) (lo : v 10 ≤ k) (hi : k < v 10+360) (away : k < v 10+16 ∨ v 10+24 ≤ k) :
    a k = m k := by
  have := visit.stack
  have := entry.top
  have := entry.high
  have := entry.machine
  have := space.machine
  exact writes k (by omega) (by omega) (by omega) (by omega) away (by omega) (by omega)

theorem ArgWrites.registers (writes : ArgWrites v w workspace width a m)
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len) (fields : RegisterFields v m workspace width) :
    RegisterFields v a workspace width := by
  have machine := writes.machineByte visit entry space
  have := visit.stack
  refine ⟨(read_same _ _ ?_).trans fields.pool, (read_same _ _ ?_).trans fields.shadow,
    (read_same _ _ ?_).trans fields.pointer, (read_same _ _ ?_).trans fields.size⟩
  · exact fun k lo hi => machine k (by omega) (by omega) (by omega)
  · exact fun k lo hi => writes.localByte visit entry space.toRegisterSpace k
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact fun k lo hi => machine k (by omega) (by omega) (by omega)
  have := visit.low
  have := space.room
  have := space.machine
  have away := space.away
  unfold OutsideWrite at away
  exact fun k lo hi => writes k (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem ArgWrites.selection (writes : ArgWrites v w workspace width a m)
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : RegisterSpace domain v workspace width) (fields : Selection v m id arity) :
    Selection v a id arity := by
  have := visit.stack
  have := id.toNat_lt
  refine ⟨(read_same _ _ ?_).trans fields.table, (read_same _ _ ?_).trans fields.inputs⟩
  · exact fun k lo hi => writes.localByte visit entry space k
      (by omega) (by omega) (by omega) (by omega) (by omega)
  intro k lo hi
  unfold row at lo hi
  exact writes.localByte visit entry space k (by omega) (by omega) (by omega) (by omega) (by omega)

theorem ArgWrites.slot (writes : ArgWrites v w workspace width a m)
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : RegisterSpace domain v workspace width) :
    ordinarySlot v a index ↔ ordinarySlot v m index := by
  have := visit.stack
  have same : readLE a 2 (v 2+10056) = readLE m 2 (v 2+10056) :=
    read_same _ _ fun k lo hi => writes.localByte visit entry space k
      (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold ordinarySlot
  rw [same]

theorem ExecBudget.receipt (budget : ExecBudget v m work calls)
    (visit : Writer v w) (next : Work) : ExecBudget v (WalkBatch.receipt w m next) next calls := by
  unfold WalkBatch.receipt
  rw [visit.machine]
  refine ⟨?_, read_store _ _ _ _ next.remaining.toNat_lt, ?_, ?_⟩
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ next.spent.toNat_lt
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact budget.dispatched
  rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
  exact budget.pool

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
