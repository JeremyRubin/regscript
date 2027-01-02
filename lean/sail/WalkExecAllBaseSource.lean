import WalkExecAllBaseBodies
import WalkExecAllPairRetained
import WalkExecAllWritePrepare

/-! Source resolution in the base switch. Both the first descriptor
  and any subsequent descriptor live inside the same stack frame.
  A successful borrow stays outside that frame and the reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {ret : Nat} {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

structure BaseHandler (e : Main) (lengths storage slots : Nat) (site : BatchId.Site)
    (policy take reader : Nat) (sites : BaseSites) (writer cell : Nat) : Prop where
  ctrl : Control e (Cells e lengths storage)
  origin : e.addr = 0x1bca0
  control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader
  links : BaseReads e.text e.bytes e.addr e.start sites.base sites.byte
  move : PolicyOp.Move.Linked e.text e.bytes policy sites.operand sites.source writer cell
  access : SourceOp.AccessCode (loadLinked e.text 0) sites.source
  space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width
  arena : ArenaSpace e.domain e.v e.workspace slots e.width
  gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace
  endPtr : e.workspace+(3080+15*e.width) < 2^64
  rom : 0x1c008 ≤ 0x1bca0+e.bytes.length

def BaseSource (e : Main) (s : Cpu) (t u : Registers) (pc : Nat) (m : RAM) :
    Option Bytes → Prop
  | none => SourceOp.Back e.text e.domain s u pc 0 m
  | some xs => ∃ ptr, ptr ≠ 0 ∧ SourceOp.Back e.text e.domain s u pc 1 (SourceOp.output u ptr xs.length m) ∧
      SourceOp.Borrow e.domain (SourceOp.output u ptr xs.length m) ptr xs ∧
      SourceOp.MeterClear (u 10) ptr xs.length ∧
      (ptr+xs.length ≤ BaseOp.base t ∨ t 2 ≤ ptr) ∧
      (ptr+xs.length ≤ t 11 ∨ t 11+24 ≤ ptr) ∧ xs.length ≤ 520

-- The reduction loop tests the actual pointer to distinguish a
-- vector from a repeated byte, even for a zero-length vector.
theorem SourcePointer.nonzero (pointer : SourcePointer e a lengths storage st xs ptr)
    (cells : Cells e lengths storage st a) : ptr ≠ 0 := by
  rcases pointer.source with direct | bank
  · unfold DirectPointer at direct
    omega
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := bank
  have positive : 0 < storage := by
    rw [cells.backing.address]
    unfold bankBase residentBase
    split <;> omega
  unfold SourceOp.payloadPtr SourceOp.slotPtr
  split <;> omega

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.source
    (cells : Cells e lengths storage st m)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls (k.reader e.activation e.dir pos rest) e.activation.stack)
    (ordinal : currentOrdinal e.v m = k.ids.head?)
    (abi : BaseArgs e.v t e.start b ret)
    (target : u 10 = t 10) (inside : BaseOp.base t ≤ u 12 ∧ u 12+16 ≤ t 2)
    (input : SourceOp.Args u pc sel)
    (hit : Link.AtPC e.text e.domain s fuel sites.source u m) :
    BaseSource e s t u pc m (SourceOp.value st.registers st.banks k.ids.head? sel) := by
  have machine := target.trans abi.machine
  have := abi.sp
  have := abi.reader
  have := handler.space.rom
  unfold BaseOp.base at inside
  have scratch : e.v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ e.v 2 := by omega
  rw [handler.origin] at state
  have data := state.operandInputs handler.ctrl.entry handler.move.constants (by omega)
    (a := m) (fun _ _ _ => rfl) machine scratch
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    have missing := handler.ctrl.reads cells (RangeWrites.refl _ _) machine scratch
      handler.move.select handler.access handler.move.image hit input data
    rw [ordinal, value] at missing
    exact missing
  | some xs =>
    obtain ⟨p, back, borrow, clear, ptr⟩ := cells.resolve handler.ctrl.entry handler.space
      handler.rom handler.arena handler.gap handler.endPtr (RangeWrites.refl _ _) ordinal value
      (RangeWrites.refl _ _) machine scratch handler.move.select handler.access
      handler.move.image hit input data
    have := ptr.outsideFrame cells handler.ctrl.entry handler.space handler.rom
    exact ⟨p, ptr.nonzero cells, back, borrow, clear, by unfold BaseOp.base; omega, by omega,
      cells.sourceBound handler.arena _ _ _ value⟩

theorem BaseHandler.machine (abi : BaseArgs e.v t e.start b ret)
    (budget : ExecBudget e.v m work calls) :
    PolicyOp.VerifyMachine e.domain t m work := by
  have entry := handler.ctrl.entry
  have := abi.sp
  have := abi.machine
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  refine ⟨by omega, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by rw [abi.machine]; exact budget.spent, by rw [abi.machine]; exact budget.balance⟩
  rw [abi.machine, budget.pool]
  unfold poolBase
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
