import WalkExecAllPairRetained
import WalkExecMoveMissing
import WalkExecAllMoveStep

/-! Both selectors read the same pre-instruction registers, banks and
  loop ordinal. The first borrow remains valid across the second
  descriptor write, including when the selectors alias. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z m : RAM} {lengths storage slots pos cursor : Nat} {b kind l r : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes} {policy byte operand source writer cell : Nat}

theorem pairScratch {v : Registers} (sp : t 2+80 = v 2) (rd : t 11 = v 2+10088)
    (same : PolicyOp.Pair.Scratch t m z) : PolicyRead v m z :=
  fun i stack pos => same i (by unfold PolicyOp.base; omega) (by omega)

theorem Cells.resolveSpan {start offset : Nat} {args : Bytes} {sel : UInt8}
    (cells : Cells e lengths storage st a)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(4080+15*e.width) < 2^64)
    (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length)
    (before : RangeWrites e.v z a) (ordinal : currentOrdinal e.v z = k.ids.head?)
    (sp : t 2+80 = e.v 2) (rd : t 11 = e.v 2+10088) (machine : t 10 = e.v 10)
    (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      0x1b078 e.bytes work calls (k.reader e.activation e.dir pos args) e.activation.stack)
    (inside : offset+16 ≤ 576)
    {mem : RAM} {u : Registers} {n : Nat}
    (same : PolicyOp.Pair.Scratch t mem z)
    (invoked : PolicyOp.Pair.Call e.domain t u (e.start+538) start offset sel mem)
    (next : Link.AtPC e.text e.domain s n source u mem) :
    PolicyOp.Pair.First e.text e.domain s t u (start+5) mem
      (SourceOp.value st.registers st.banks k.ids.head? sel) := by
  have reads : OperandReads e.text e.domain e.v a st.registers st.banks := ctrl.reads cells
  have := space.rom
  have := space.room
  have held := pairScratch sp rd same
  have target := invoked.machine.trans machine
  have scratch : e.v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ e.v 2 := by
    rw [invoked.out, PolicyOp.base]
    omega
  have input := state.operandInputs ctrl.entry move.constants (by omega) held target scratch
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    have missing := reads (held.range.trans before) target scratch move.select access move.image
      next invoked.args input
    rw [ordinal, value] at missing
    exact missing
  | some xs =>
    obtain ⟨p, back, span, clear, ptr⟩ :=
      cells.resolve ctrl.entry space rom arena gap endPtr before ordinal value
        held.range target scratch move.select access move.image next invoked.args input
    exact ⟨p, back, span, clear, ptr.retained cells ctrl.entry space rom sp rd⟩

theorem Cells.resolvePair {start : Nat}
    (cells : Cells e lengths storage st a)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(4080+15*e.width) < 2^64)
    (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length)
    (before : RangeWrites e.v z a) (ordinal : currentOrdinal e.v z = k.ids.head?)
    (sp : t 2+80 = e.v 2) (rd : t 11 = e.v 2+10088) (machine : t 10 = e.v 10)
    (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      0x1b078 e.bytes work calls (k.reader e.activation e.dir pos (l::r::rest)) e.activation.stack) :
    PolicyOp.Pair.Resolve e.text e.domain s t (e.start+538) start source z l r
      (SourceOp.value st.registers st.banks k.ids.head? l)
      (SourceOp.value st.registers st.banks k.ids.head? r) := by
  have reads : OperandReads e.text e.domain e.v a st.registers st.banks := ctrl.reads cells
  have := space.rom
  have := space.room
  constructor
  · exact cells.resolveSpan ctrl move access space arena gap endPtr rom before ordinal sp rd
      machine state (by decide)
  intro mem u n same invoked next
  have held := pairScratch sp rd same
  have target := invoked.machine.trans machine
  have scratch : e.v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ e.v 2 := by
    rw [invoked.out, PolicyOp.base]
    omega
  have input := state.operandInputs ctrl.entry move.constants (by omega) held target scratch
  rw [ordinal] at input
  exact reads (held.range.trans before) target scratch move.select access move.image
    next invoked.args input

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
