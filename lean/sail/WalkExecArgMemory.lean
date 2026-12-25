import WalkExecArgFields

/-! Rebuild the operand reader and budget in the same RAM at each
  back edge. The span reader advances the cursor before payment and
  the register writer leaves that advanced cursor alone. -/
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

structure ArgMemory (domain : Nat → Prop) (v w : Registers) (m : RAM)
    (workspace width p len : Nat) (id arity : UInt8) (work : Work) (calls : UInt32)
    (bs : List UInt8) : Prop where
  fields : RegisterFields v m workspace width
  selection : Selection v m id arity
  budget : ExecBudget v m work calls
  input : Batch.Operands domain w (poolBase v) p len m bs

theorem ArgMemory.taken
    (mem : ArgMemory domain v w m workspace width p len id arity work calls bs)
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (writes : ArgWrites v w workspace width a m)
    (uncharged : ∀ k, v 10 ≤ k → k < v 10+360 → a k = m k)
    (input : Batch.Operands domain w (poolBase v) p len a rest) :
    ArgMemory domain v w a workspace width p len id arity work calls rest :=
  ⟨writes.registers visit entry space mem.fields,
    writes.selection visit entry space.toRegisterSpace mem.selection,
    mem.budget.keep uncharged, input⟩

theorem ArgMemory.charged
    (mem : ArgMemory domain v w m workspace width p len id arity work calls bs)
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len) (next : Work) :
    ArgMemory domain v w (receipt w m next) workspace width p len id arity next calls bs := by
  have writes : ArgWrites v w workspace width (receipt w m next) m := .charge visit
  have := entry.top
  have := entry.high
  have := entry.machine
  have := visit.reader
  have := visit.machine
  have := space.input
  exact ⟨writes.registers visit entry space mem.fields,
    writes.selection visit entry space.toRegisterSpace mem.selection, mem.budget.receipt visit.machine next,
    mem.input.keep fun k loc => receipt_outside _ _ _ _ (by omega)⟩

theorem ArgMemory.written {src : Nat}
    (mem : ArgMemory domain v w m workspace width p len id arity work calls bs)
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (sp : t 2+176 = w 2) (small : index < 15) (bound : n ≤ 520)
    (fits : ordinarySlot v m index → n ≤ width) :
    ArgMemory domain v w (registerRAM v t m workspace width index src n)
      workspace width p len id arity work calls bs := by
  have writes := ArgWrites.write (workspace := workspace) (p := src) visit space.toWriteSpace sp small bound fits
  have := visit.stack
  have := visit.low
  have := visit.reader
  have := entry.top
  have := entry.machine
  have := entry.high
  have := space.room
  have := space.machine
  have away := space.away
  unfold OutsideWrite at away
  refine ⟨writes.registers visit entry space mem.fields,
    writes.selection visit entry space.toRegisterSpace mem.selection,
    mem.budget.keep ?_, mem.input.keep ?_⟩
  · intro k lo hi
    exact registerRAM.keep small bound fits (by omega) (.inr (by omega))
      (by omega) (by omega) (by omega) (by omega)
  intro k loc
  rcases loc with header | ⟨lo, hi⟩
  · exact registerRAM.keep small bound fits (by omega) (.inr (by omega))
      (by omega) (by omega) (by omega) (by omega)
  exact writes.operands visit space k lo hi

theorem ArgSpace.source (space : ArgSpace domain v workspace width p len)
    (input : Batch.Operands domain w (poolBase v) p len m bs)
    (suffix : rest.length ≤ len) (inside : n ≤ rest.length) :
    WriteSource domain v (RVReader.borrowed p (len-rest.length)) n := by
  intro live
  have := input.reader.range
  have away := space.outside
  unfold OutsideWrite at away
  rw [RVReader.borrowed, if_neg space.nonnull, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, fun k lo hi => input.program k (by omega) (by omega), by unfold OutsideWrite; omega⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
