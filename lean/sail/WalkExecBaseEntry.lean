import WalkExecBaseCall
import ExecBaseEntry

/-! Connect the charged header to the linked body of each base opcode.
  Only the eight spill words in the existing mapped walk stack change.
  The live reader, meter, constants and both callers survive the switch. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w t caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count base : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {bs : List UInt8}

structure BaseDispatch (text bytes : List Nat) (addr start base : Nat) : Prop
    extends BaseCode text start base where
  entry : BaseOp.Entry (loadLinked text 0) base
  table : ∀ {domain m}, Link.Rodata domain addr bytes m → BaseOp.Table domain m base

theorem BaseArgs.stack (args : BaseArgs v t start b) (entry : DequeCaller domain v caller pc)
    (room : 1728 ≤ v 2) : BaseOp.Stack domain t (start+356) := by
  have := args.sp
  exact ⟨args.fits, args.link, by omega, fun k lo hi => entry.stack k (by omega) (by omega)⟩

theorem BaseArgs.savedState (args : BaseArgs v t start b)
    (entry : DequeCaller domain v caller pc) (room : 1728 ≤ v 2)
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs) :
    WalkSpills v (BaseOp.saved t m) m ∧
    ExecutionState domain v (BaseOp.saved t m) (caller 11) program count addr bytes
      work calls cur fs := by
  have stack := args.stack entry room
  have := stack.top
  have := args.sp
  have same : VisitWrites v (BaseOp.saved t m) m :=
    fun k away _ => BaseOp.saved.keep stack.room (by omega)
  have keep (k : Nat) (hi : v 2 ≤ k) : BaseOp.saved t m k = m k :=
    BaseOp.saved.keep stack.room (by omega)
  have driver := state.driver
  refine ⟨fun k h => BaseOp.saved.keep stack.room (by omega), state.driven entry same.driver ?_⟩
  refine ⟨driver.data.keep entry same.driver, same.stack driver.stack,
    ⟨(read_same _ _ ?_).trans driver.current.pointer,
      (read_same _ _ ?_).trans driver.current.length,
      (read_same _ _ ?_).trans driver.current.position⟩,
    (read_same _ _ ?_).trans driver.depth, driver.bounds, driver.valid⟩
  all_goals exact fun k lo hi => keep k (by omega)

theorem baseIndex (route : handler b = 206) :
    b.toNat / 16 < 15 ∧ BaseOp.offset (b.toNat / 16) ≠ 826 := by
  have allowed := ((baseRoute b).mp route).1
  generalize b.toNat / 16 = op at *
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Instruction.baseEntry
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : BaseDispatch text bytes addr start base) (entry : DequeCaller domain v caller pc)
    (room : 1728 ≤ v 2) (route : handler b = 206) :
    ∃ t r fuel, let a := BaseOp.saved t m
      WalkCaller domain v w t caller pc a site owner ∧ BaseArgs v t start b ∧
      ExecutionState domain v a (caller 11) program count addr bytes work calls cur fs ∧
      BaseOp.Active domain t r (start+356) a ∧
      Link.AtPC text domain s fuel (base + BaseOp.offset (b.toNat / 16)) r a := by
  obtain ⟨t, _, frame, call, hit⟩ := step.baseCall code.toBaseCode route
  obtain ⟨spills, state⟩ := call.savedState entry room step.state
  obtain ⟨r, active, selected⟩ := code.entry.run (i := ⟨b.toNat / 16, (baseIndex route).1⟩)
    code.exit.image hit (call.stack entry room) call.op (code.table state.rom.toRodata)
  exact ⟨t, r, _, frame.keep spills, call, state, active, selected⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
