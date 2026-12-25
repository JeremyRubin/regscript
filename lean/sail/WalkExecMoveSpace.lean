import WalkExecMoveRead
import WalkExecVerifyCall
import WalkExecWriteMemory
import PolicyDataLiteral

/-! A writer can be called directly from policy or through put_bool.
  The register mask lies in the active deque. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc p len start byte policy fuel d : Nat} {b kind : UInt8} {bs : List UInt8}

open CSource.Charge
variable {caller : Registers} {bytes : List Nat} {site owner count workspace slots width : Nat}
  {origin size romSize operand source writer cell : Nat} {program : List UInt8} {work : Work}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {sel : UInt8}

structure MoveSpace (domain : Nat → Prop) (v : Registers)
    (origin size romSize workspace width : Nat) : Prop where
  room : execStackDepth ≤ v 2
  mapped : Mapped domain (execStackDepth-256) (v 2-execStackDepth)
  wire : origin+size ≤ v 2-execStackDepth ∨ v 2+22576 ≤ origin
  rom : 0x1b078+romSize ≤ v 2-execStackDepth ∨ v 2+22576 ≤ 0x1b078 ∧ v 10+360 ≤ 0x1b078
  cells : workspace+(4080+15*width) ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace

theorem MoveSpace.stack (space : MoveSpace domain v origin size romSize workspace width)
    (entry : DequeCaller domain v caller pc)
    (frame : WalkCaller domain v w t caller pc a site owner)
    (call : PackedCall domain w t (site+214) (start+538) b kind a) :
    PolicyOp.Stack domain t (start+538) := by
  have := frame.args.sp
  have := call.top
  have := space.room
  refine ⟨call.fits, call.resume, by omega, ?_⟩
  intro k lo hi
  unfold PolicyOp.base at lo hi
  by_cases low : k < v 2-256
  · exact space.mapped k (by omega) (by omega)
  exact entry.stack k (by omega) (by omega)

theorem PackedCall.verifyMachine {ret : Nat}
    (call : PackedCall domain w t (site+214) ret b kind a)
    (entry : DequeCaller domain v caller pc)
    (frame : WalkCaller domain v w t caller pc a site owner)
    (data : ExecBudget v a work calls) :
    PolicyOp.VerifyMachine domain t a work := by
  have machine := call.machine.trans frame.call.machine
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  have := frame.args.sp
  have := call.top
  refine ⟨by omega, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by rw [machine]; exact data.spent, by rw [machine]; exact data.balance⟩
  rw [machine, data.pool]
  unfold poolBase
  omega

theorem MoveSpace.resident (space : MoveSpace domain v origin size romSize workspace width)
    (entry : DequeCaller domain v caller pc)
    (frame : WalkCaller domain v w t caller pc a site owner)
    (call : PackedCall domain w t (site+214) (start+538) b kind a)
    (arena : ArenaSpace domain v workspace slots width)
    (fields : RegisterFields v m workspace width)
    (same : VisitWrites v a m) :
    PolicyOp.Move.Workspace domain t a (poolBase v) (readLE m 2 (v 2+10056)) workspace width := by
  have machine := call.machine.trans frame.call.machine
  have := call.reader.trans frame.call.reader
  have := entry.top
  have := entry.high
  have := entry.machine
  have := frame.args.sp
  have := call.top
  have := space.room
  have := space.cells
  have room := arena.room
  have gap := arena.safe.2
  unfold workspaceSize at room gap
  have base : PolicyOp.base t = t 2-624 := rfl
  have pool : poolBase v = v 2+8184 := rfl
  refine ⟨by omega, fun k lo hi => space.mapped k (by omega) (by omega),
    ?_, by omega, fun k lo hi => entry.stack k (by omega) (by omega), ?_, ?_, by omega,
    fun k lo hi => arena.mapped k lo (by unfold workspaceSize; omega),
    by omega, ?_, arena.widthBound.1, arena.widthBound.2⟩
  · rw [machine]
    exact (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans fields.pool
  · rw [pool]
    exact read_same _ _ fun k lo hi => same k (by omega) (by omega)
  · rw [machine]
    exact (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans fields.pointer
  exact (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans fields.size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
