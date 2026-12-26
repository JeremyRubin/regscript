import WalkExecAllBaseMemory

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
    let p := e.caller 11+(e.activation.origin e.dir)
    let total := pos+4+rest.length
    let m1 := BaseOp.readRAM t 1583 total (hi::lo::off::rest) m
    Mapped e.domain 1648 (BaseOp.base t) ∧ t 2 ≤ t 11 ∧ t 10+352 ≤ 2^64 ∧
      Mapped e.domain 24 (t 11) ∧ Mapped e.domain total p ∧
      (p+total ≤ BaseOp.base t ∨ t 2 ≤ p) ∧ OperandReader (t 11) p total m1 (lo::off::rest) := by
  intro p total m1
  obtain ⟨mapped, above, room, apart⟩ := initial.readerSpace entry space
  have wire := initial.wire
  have input := initial.input
  have := initial.active.stack.top
  have size : pos+1+([hi,lo,off]++rest).length = total := by
    rw [List.length_append, ← Nat.add_assoc]
    rfl
  rw [size] at wire input apart
  exact ⟨mapped, above, room, initial.header, wire, apart,
    BaseOp.readRAM.tail input (by omega) (by omega)⟩

theorem BaseEntry.digitsMemory
    (initial : BaseEntry e base k pos b [hi,lo,off] rest s w t q m (Batch.unitCost work) (calls+1))
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x19188) (before : BeforeArgs e.v m a)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ([hi,lo,off]++rest)
      st s a z work calls cursor w) :
    let total := pos+4+rest.length
    let m1 := BaseOp.readRAM t 1583 total (hi::lo::off::rest) m
    let m2 := BaseOp.readRAM t 1567 total (lo::off::rest) m1
    let m3 := BaseOp.readRAM t 1568 total (off::rest) m2
    OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) total m3 rest →
      ReadStep e.v m3 a ∧ WalkSpills e.v m3 m ∧
      WriteState e lengths storage k (pos+4) rest (dispatchState st) m3
        (Batch.unitCost work) (calls+1) cursor := by
  intro total m1 m2 m3 input
  have := initial.active.stack.top
  apply initial.readState entry space arena origin before paid
  · intro i outside cursor
    unfold m3 m2 m1
    iterate 3 rw [BaseOp.readRAM.keep _ (by omega) cursor]
  rw [List.length_append, ← Nat.add_assoc]
  exact input

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
