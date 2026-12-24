import WalkExecStoreRun
import WalkExecResultWords

/-! The writer can touch the register backing. All remaining
  caller bytes still have their original values on either return. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {v w t u caller : Registers}
  {text bytes : List Nat} {pc site start addr policy workspace width slots owner count index src : Nat}
  {program bs : List UInt8} {b sel : UInt8} {file : Register → Bytes}
  {cur : Suspended} {fs : List Suspended} {work next : Work} {calls : UInt32}
  {origin size romSize k : Nat}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {l : Site}
  {byte operand source writer cell take reader : Nat}
open SourceOp ReleaseInterpreter
variable {dir : ReleaseControl.Directory} {stream : List UInt8} {cost fee ticks length pos : Nat}
  {initial : RAM} {answer : Option ReleaseMachine.State}
  {host : ReleaseMachine.Host} {services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State}

theorem MoveSpace.toPolicySpace (space : MoveSpace domain v origin size romSize workspace width) :
    PolicySpace domain v origin size 0x1b078 romSize := by
  have := space.room
  have := space.wire
  have := space.rom
  exact ⟨by omega, fun k lo hi => space.mapped k (by omega) (by omega), by omega, by omega⟩

theorem StoreWrites.preserve (writes : StoreWrites v workspace width a m)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v origin size romSize workspace width)
    (clear : readLE m 2 (v 2+10056) = 0) : readLE a 2 (v 2+10056) = 0 := by
  have := space.cells
  have := entry.machine
  have := entry.top
  have := entry.high
  exact (read_same _ _ fun k lo hi =>
    writes k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans clear

theorem ResultWords.registers {v : Registers} {m a : RAM} {st : ReleaseMachine.State}
    (words : ResultWords v m work st a) (file : Register → Bytes) :
    ResultWords v m work {st with registers := file} a :=
  ⟨words.spent, words.remaining, words.dispatched, words.hashCalls, words.hashBlocks⟩

theorem CallerBytes.store (kept : CallerBytes v workspace width owner size initial m)
    (same : StoreWrites v workspace width a m) :
    CallerBytes v workspace width owner size initial a := by
  intro k byte away
  have := byte.stack
  have := byte.machine
  have := byte.tables
  exact (same k (by omega) (by omega) (by omega) (by omega) (by omega) byte.payload).trans
    (kept k byte away)

theorem FailedRange.result (bad : FailedRange text domain s v caller pc m site owner)
    (kept : CallerBytes v workspace width owner size initial m)
    (fail : answer.isSome = false) :
    ResultAtFree text domain s v caller pc site owner workspace width size initial work answer := by
  obtain ⟨z, writes, done⟩ := bad
  exact ⟨z, by rw [fail]; exact done, kept.store writes.store, fun st eq => by simp [eq] at fail⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
