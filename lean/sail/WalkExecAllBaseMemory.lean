import WalkExecAllBase
import WalkExecAllWritePrepare

/-! The base handlers can write their scratch frame and advance the
  reader. Consuming the scanned span leaves the source cells and
  dispatch budget ready for the handler-specific charge. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {ret : Nat} {e : Main} {k : Scope} {s : Cpu} {w t q : Registers} {a z m mem : RAM}
  {base pos slots lengths storage cursor : Nat} {b : UInt8} {args rest : Bytes}
  {st : State} {work : Work} {calls : UInt32}

theorem BaseEntry.readerSpace
    (initial : BaseEntry e base k pos b args rest s w t q m work calls ret)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width) :
    let p := e.caller 11+(e.activation.origin e.dir)
    let total := pos+1+(args++rest).length
    Mapped e.domain 1648 (BaseOp.base t) ∧ t 2 ≤ t 11 ∧ t 10+352 ≤ 2^64 ∧
      (p+total ≤ BaseOp.base t ∨ t 2 ≤ p) := by
  have := initial.abi.sp
  have := initial.abi.reader
  have := initial.active.stack.top
  have := space.room
  have := space.wire
  have stop := initial.state.driver.bounds.2
  simp only [Scope.reader] at stop
  refine ⟨?_, by omega, by rw [initial.abi.machine, entry.machine]; exact entry.room, by omega⟩
  intro i low high
  by_cases below : i < e.v 2-4016
  · exact space.mapped i (by omega) (by omega)
  exact entry.stack i (by omega) (by omega)

theorem BaseEntry.readState
    (initial : BaseEntry e base k pos b args rest s w t q m (Batch.unitCost work) (calls+1) ret)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x1bca0) (before : BeforeArgs e.v m a)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (same : ∀ i, (i < BaseOp.base t ∨ t 2 ≤ i) → (i < t 11+16 ∨ t 11+24 ≤ i) → mem i = m i)
    (input : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) (pos+1+(args++rest).length) mem rest) :
    ReadStep e.v mem a ∧ WalkSpills e.v mem m ∧
      WriteState e lengths storage k (pos+1+args.length) rest (dispatchState st) mem
        (Batch.unitCost work) (calls+1) cursor := by
  have := initial.abi.sp
  have := initial.abi.reader
  have := initial.active.stack.top
  have read : ReadStep e.v mem m := fun i area pos _ => same i (by omega) (by omega)
  have changes : ReadStep e.v mem a := fun i area pos fee =>
    (read i area pos fee).trans (before i (by omega) pos fee)
  refine ⟨changes, fun i spills => same i (by omega) (by omega), ?_⟩
  have := entry.top
  have := entry.high
  have := entry.machine
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have position := input.pos
  rw [initial.abi.reader, List.length_append, ← Nat.add_assoc, Nat.add_sub_cancel] at position
  have state := readArgs initial.state entry origin space read
    (initial.state.budget.keep (fun i lo _ => same i (by omega) (by omega))) position
  rw [← free] at state
  have ready := paid.writeState (args := args) (rest := rest) entry space arena
    (Nat.zero_le _) changes state
  rw [free] at ready
  exact ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
