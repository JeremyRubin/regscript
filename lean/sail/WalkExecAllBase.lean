import WalkExecAllOrdinarySteps
import WalkExecAllFlags
import WalkExecBaseByte

/-! Enter the linked base operation switch from a paid ordinary instruction.
  Each handler gets the scanned operand split and the post-header reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl
open Verifier CSource.Charge

variable {e : Main} {k : Scope} {base pos cursor : Nat} {b : UInt8} {args rest : Bytes}
  {s : Cpu} {a m z : RAM} {w t r : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {effects : ReleaseControl.Effects State}
  {defs : List Routine} {data : Payload}

structure BaseEntry (e : Main) (base : Nat) (k : Scope) (pos : Nat) (b : UInt8)
    (args rest : Bytes) (s : Cpu) (w t r : Registers) (m : RAM) (work : Work)
    (calls : UInt32) : Prop where
  fields : BaseOperands b args rest
  caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner
  abi : BaseArgs e.v t e.start b
  state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
    e.addr e.bytes work calls (k.reader e.activation e.dir (pos+1) (args++rest)) e.activation.stack
  active : BaseOp.Active e.domain t r (e.start+356) m
  packed : BaseOp.Packed e.domain t m
  header : Mapped e.domain 24 (t 11)
  wire : Mapped e.domain (pos+1+(args++rest).length) (e.caller 11+(e.activation.origin e.dir))
  input : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) (pos+1+(args++rest).length)
    m (args++rest)
  hit : ∃ fuel, Link.AtPC e.text e.domain s fuel (base+BaseOp.offset (b.toNat/16)) r m

theorem Paid.baseEntry
    (h : Paid e inv k pos b (args++rest) st s a z work calls cursor w)
    (code : BaseDispatch e.text e.bytes e.addr e.start base)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (room : 1728 ≤ e.v 2)
    (route : handler b = 206) (fields : BaseOperands b args rest) :
    ∃ m t r, BeforeArgs e.v m a ∧ BaseEntry e base k pos b args rest s w t r m
      (Batch.unitCost work) (calls+1) := by
  obtain ⟨t, r, fuel, frame, abi, state, active, hit⟩ := h.op.baseEntry code entry room route
  have head := Suspended.rest_after h.before.head
  rw [Scope.afterByte h.before.head] at state head
  obtain ⟨caller, input⟩ := h.op.call.active h.op.args entry state.driver
  have rd : t 11 = w 12 := abi.reader.trans h.op.call.reader.symm
  rw [head, ← rd] at input
  have := abi.sp
  have := entry.room
  have eq := abi.machine.trans entry.machine
  have packed : BaseOp.Packed e.domain t (BaseOp.saved t z) := by
    refine ⟨by omega, fun k lo hi => entry.mapped k (by omega) (by omega), ?_⟩
    rw [abi.machine, state.budget.pool]
    unfold poolBase
    omega
  have stack := abi.stack entry room
  have := stack.top
  have changes : VisitWrites e.v (BaseOp.saved t z) z :=
    fun i away _ => BaseOp.saved.keep stack.room (by omega)
  exact ⟨_, t, r, changes.before.trans h.writes, fields, frame, abi, state, active, packed,
    by rw [rd]; exact caller.header, caller.program, input, fuel, hit⟩

def BaseStep (svc : Link.Services) (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (base : Nat) (k : Scope) (pos : Nat) (b : UInt8) (args rest : Bytes) :=
  ∀ {st s a z work calls cursor w t r m},
    Paid e (invariant e data) k pos b (args++rest) st s a z work calls cursor w →
    BeforeArgs e.v m a →
    BaseEntry e base k pos b args rest s w t r m (Batch.unitCost work) (calls+1) →
    ServiceRun svc (e.model (invariant e data) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (invariant e data) k (pos+1+args.length) rest)

theorem BaseStep.paid {svc : Link.Services} (step : BaseStep svc e data effects defs base k pos b args rest)
    (code : BaseDispatch e.text e.bytes e.addr e.start base)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (room : 1728 ≤ e.v 2)
    (route : handler b = 206) (fields : BaseOperands b args rest) :
    ServiceOrdinaryStep svc e data effects defs k pos b args rest := by
  intro st s a z work calls cursor w h
  obtain ⟨m, t, r, kept, live⟩ := h.baseEntry code entry room route fields
  exact step h kept live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
