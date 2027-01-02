import WalkExecAllPairRetained
import WalkExecMoveEntry
import WalkExecVerifyRun
import WalkExecAllMoveStep

/-! Resolve selectors against the same pre-instruction registers, banks
  and loop ordinal. Each borrow survives writes to either the physical
  cursor or a local reader in the walk or ALU frame. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z m : RAM} {lengths storage slots pos cursor : Nat} {b kind l r : UInt8}
  {work : Work} {calls : UInt32} {policy byte operand source writer cell : Nat}

theorem pairScratch {v : Registers} (sp : t 2+112 = v 2) (rd : t 11 = v 2+10088)
    (same : PolicyOp.Pair.Scratch t m z) : PolicyRead v m z :=
  fun i stack pos => same i (by unfold PolicyOp.base; omega) (by omega)

section

variable
    (cells : Cells e lengths storage st a)
    (ctrl : Control e (Cells e lengths storage))
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1c008 ≤ 0x1bca0+e.bytes.length)
    (before : RangeWrites e.v z a) (ordinal : currentOrdinal e.v z = k.ids.head?)

include cells ctrl move access space arena gap endPtr rom before ordinal

theorem Cells.resolveSpanWith {pc start offset : Nat} {cur : Suspended} {sel : UInt8}
    (depth : t 2+112 ≤ e.v 2 ∧ e.v 2 ≤ t 2+192)
    (reader : t 11 = e.v 2+10088 ∨ t 2 ≤ t 11 ∧ t 11+24 ≤ e.v 2)
    (machine : t 10 = e.v 10)
    (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      0x1bca0 e.bytes work calls cur e.activation.stack)
    (inside : offset+16 ≤ 592)
    {mem : RAM} {u : Registers} {n : Nat}
    (same : PolicyOp.Pair.Scratch t mem z)
    (invoked : PolicyOp.Pair.Call e.domain t u pc start offset sel mem)
    (next : Link.AtPC e.text e.domain s n source u mem) :
    PolicyOp.Pair.First e.text e.domain s t u (start+5) mem
      (SourceOp.value st.registers st.banks k.ids.head? sel) := by
  have reads : OperandReads e.text e.domain e.v a st.registers st.banks := ctrl.reads cells
  have := space.rom
  have := space.room
  have held (i : Nat) (stack : i < e.v 2-writerDepth ∨ e.v 2 ≤ i)
      (pos : i < e.v 2+10104 ∨ e.v 2+10112 ≤ i) : mem i = z i :=
    same i (by unfold PolicyOp.base; omega) (by omega)
  have range : RangeWrites e.v mem z := fun i stack pos _ _ => held i stack (by omega)
  have target := invoked.machine.trans machine
  have scratch : e.v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ e.v 2 := by
    rw [invoked.out, PolicyOp.base]
    omega
  have input := state.operandInputsWithin ctrl.entry move.constants (by omega) held target scratch
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    have missing := reads (range.trans before) target scratch move.select access move.image
      next invoked.args input
    rw [ordinal, value] at missing
    exact missing
  | some xs =>
    obtain ⟨p, back, span, clear, ptr⟩ :=
      cells.resolve ctrl.entry space rom arena gap endPtr before ordinal value
        range target scratch move.select access move.image next invoked.args input
    have := ptr.outsideFrame cells ctrl.entry space rom
    refine ⟨p, back, span, clear, ?_⟩
    intro _
    unfold PolicyOp.base
    omega

theorem Cells.resolveSpan {pc start offset : Nat} {args : Bytes} {sel : UInt8}
    (sp : t 2+112 = e.v 2) (rd : t 11 = e.v 2+10088) (machine : t 10 = e.v 10)
    (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      0x1bca0 e.bytes work calls (k.reader e.activation e.dir pos args) e.activation.stack)
    (inside : offset+16 ≤ 592)
    {mem : RAM} {u : Registers} {n : Nat}
    (same : PolicyOp.Pair.Scratch t mem z)
    (invoked : PolicyOp.Pair.Call e.domain t u pc start offset sel mem)
    (next : Link.AtPC e.text e.domain s n source u mem) :
    PolicyOp.Pair.First e.text e.domain s t u (start+5) mem
      (SourceOp.value st.registers st.banks k.ids.head? sel) :=
  cells.resolveSpanWith ctrl move access space arena gap endPtr rom before ordinal
    (by omega) (.inl rd) machine state inside same invoked next

theorem Cells.resolveAluSpan {ret start offset : Nat} {cur : Suspended} {sel : UInt8}
    (sp : t 2+192 = e.v 2) (rd : t 11 = t 2+8) (machine : t 10 = e.v 10)
    (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      0x1bca0 e.bytes work calls cur e.activation.stack)
    (inside : offset+16 ≤ 592)
    {mem : RAM} {u : Registers} {n : Nat}
    (same : PolicyOp.Pair.Scratch t mem z)
    (invoked : PolicyOp.Pair.Call e.domain t u ret start offset sel mem)
    (next : Link.AtPC e.text e.domain s n source u mem) :
    PolicyOp.Pair.First e.text e.domain s t u (start+5) mem
      (SourceOp.value st.registers st.banks k.ids.head? sel) :=
  cells.resolveSpanWith ctrl move access space arena gap endPtr rom before ordinal
    (by omega) (.inr (by omega)) machine state inside same invoked next

theorem Cells.resolveAluPair {ret start : Nat} {cur : Suspended}
    (sp : t 2+192 = e.v 2) (rd : t 11 = t 2+8) (machine : t 10 = e.v 10)
    (state : ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      0x1bca0 e.bytes work calls cur e.activation.stack) :
    PolicyOp.Pair.Resolve e.text e.domain s t ret start source z l r
      (SourceOp.value st.registers st.banks k.ids.head? l)
      (SourceOp.value st.registers st.banks k.ids.head? r) := by
  constructor
  · exact cells.resolveAluSpan ctrl move access space arena gap endPtr rom before ordinal
      sp rd machine state (by decide)
  intro mem u n same invoked next
  have second := cells.resolveAluSpan ctrl move access space arena gap endPtr rom before ordinal
    sp rd machine state (by decide) same invoked next
  cases value : SourceOp.value st.registers st.banks k.ids.head? r with
  | none => rw [value] at second; exact second
  | some xs =>
    rw [value] at second
    obtain ⟨p, back, span, clear, _⟩ := second
    exact ⟨p, back, span, clear⟩

end

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
