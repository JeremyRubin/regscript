import WalkExecAllBase
import WalkExecAllWritePrepare

/-! DIGITS keeps all three operand bytes in the base frame until the
  selector resolves. The reader advances past the offset before any
  source lookup or per-digit charge. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {s : Cpu} {w t q : Registers} {a z m : RAM}
  {base pos slots lengths storage cursor : Nat} {b hi lo off : UInt8} {rest : Bytes}
  {st : State} {work : Work} {calls : UInt32}

theorem BaseEntry.digitsReader
    (initial : BaseEntry e base k pos b [hi,lo,off] rest s w t q m work calls)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width) :
    let p := e.caller 11+e.dir.starts.1
    let total := pos+4+rest.length
    let m1 := BaseOp.readRAM t 536 total (hi::lo::off::rest) m
    Mapped e.domain 1648 (BaseOp.base t) ∧ t 2 ≤ t 11 ∧ t 10+360 ≤ 2^64 ∧
      Mapped e.domain 24 (t 11) ∧ Mapped e.domain total p ∧
      (p+total ≤ BaseOp.base t ∨ t 2 ≤ p) ∧ OperandReader (t 11) p total m1 (lo::off::rest) := by
  intro p total m1
  have := initial.abi.sp
  have := initial.abi.reader
  have := initial.active.stack.top
  have := space.room
  have stop := initial.state.driver.bounds.2
  have wire := initial.wire
  have input := initial.input
  have size : pos+1+([hi,lo,off]++rest).length = total := by
    change pos+1+(hi::lo::off::rest).length = pos+4+rest.length
    simp only [List.length_cons]
    omega
  simp only [Scope.reader, size] at stop wire input
  have apart : p+total ≤ BaseOp.base t ∨ t 2 ≤ p := by
    have := space.wire
    unfold p
    omega
  refine ⟨?_, by omega, by rw [initial.abi.machine, entry.machine]; exact entry.room,
    initial.header, wire, apart, BaseOp.readRAM.tail input (by omega) (by omega)⟩
  intro i low high
  by_cases below : i < e.v 2-256
  · exact space.mapped i (by omega) (by omega)
  exact entry.stack i (by omega) (by omega)

theorem BaseEntry.digitsMemory
    (initial : BaseEntry e base k pos b [hi,lo,off] rest s w t q m (Batch.unitCost work) (calls+1))
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x1b078) (before : BeforeArgs e.v m a)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ([hi,lo,off]++rest)
      st s a z work calls cursor w) :
    let total := pos+4+rest.length
    let m1 := BaseOp.readRAM t 536 total (hi::lo::off::rest) m
    let m2 := BaseOp.readRAM t 1566 total (lo::off::rest) m1
    let m3 := BaseOp.readRAM t 1568 total (off::rest) m2
    OperandReader (t 11) (e.caller 11+e.dir.starts.1) total m3 rest →
      ReadStep e.v m3 a ∧ WalkSpills e.v m3 m ∧
      WriteState e lengths storage k (pos+4) rest (dispatchState st) m3
        (Batch.unitCost work) (calls+1) cursor := by
  intro total m1 m2 m3 input
  have := initial.abi.sp
  have := initial.abi.reader
  have := initial.active.stack.top
  have same (i : Nat) (outside : i < BaseOp.base t ∨ t 2 ≤ i)
      (cursor : i < t 11+16 ∨ t 11+24 ≤ i) : m3 i = m i := by
    unfold m3 m2 m1
    iterate 3 rw [BaseOp.readRAM.keep _ (by omega) cursor]
  have read : ReadStep e.v m3 m := fun i area pos _ => same i (by omega) (by omega)
  have changes : ReadStep e.v m3 a := fun i area pos fee =>
    (read i area pos fee).trans (before i (by omega) pos fee)
  refine ⟨changes, fun i spills => same i (by omega) (by omega), ?_⟩
  have := entry.top
  have := entry.high
  have := entry.machine
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have state := readArgs (args := [hi,lo,off]) (rest := rest) initial.state entry origin space read
    (initial.state.budget.keep (fun i lo _ => same i (by omega) (by omega)))
    (by
      have position := input.pos
      rw [initial.abi.reader] at position
      exact position.trans (Nat.add_sub_cancel _ _))
  rw [← free] at state
  have ready := paid.writeState (args := [hi,lo,off]) (rest := rest) entry space arena
    (Nat.zero_le _) changes state
  rw [free] at ready
  exact ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
