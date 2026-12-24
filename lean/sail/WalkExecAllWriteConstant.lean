import WalkExecAllWriteRegisterStep
import WalkExecAllPushRun

/-! Both forms of constant call the same value writer. Their source
  is in the program or the read-only table, so it remains valid across
  the spill frame and either kind of length store. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge

variable {e : Main} {lengths storage slots writer cell push policy take reader : Nat}
  {l : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem ConstantWriter.run
    (store : PolicyOp.Move.Writer (loadLinked e.text 0) writer cell)
    (route : PushOp.Route (loadLinked e.text 0) writer push)
    (writerCode : PushOp.Code (loadLinked e.text 0) push)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (address : e.addr = 0x1b078) (width : e.width = 520) :
    ConstantWriter e lengths storage effects defs writer := by
  intro k pos b args rest st s a z work calls cursor w m pc u p xs cost
    paid call read state sp source fits enough returned
  have image := control.driver.image
  by_cases small : b.toNat%16 < 15
  · exact call.registerStep paid read state sp source fits enough returned image store
      entry space arena apart address control width small
  have dst : b.toNat%16 = 15 := by omega
  have changes : ReadStep e.v m a :=
    read.trans (fun i stack pos fee => paid.writes i (by omega) pos fee)
  obtain ⟨_, hit⟩ := call.hit
  have machine := call.machine.trans entry.machine
  obtain ⟨t, kept, request, next⟩ := route.run store.route image hit call.link
    (call.dst.trans dst) (by rw [machine]; exact entry.room)
    (fun i lo hi => entry.mapped i (by omega) (by omega))
    (by rw [call.machine]; exact state.budget.pool)
    (show poolBase e.v ≠ 0 by unfold poolBase; omega)
  rw [call.ptr, call.len] at request
  have frame := call.stack entry space sp kept request.link next
  have top := kept 2 rfl
  have room := frame.room
  have stack : PushOp.Stack e.domain t pc := by
    refine ⟨frame.fits, frame.link, by omega, ?_⟩
    intro i lo hi
    unfold PushOp.base at lo hi
    exact frame.mapped i (by unfold CellWrite.base; omega) (by unfold CellWrite.base; omega)
  have resume : WriteReturn e t m pc := by
    rintro back r ok ⟨fuel, v, regs, answer, reached⟩ saved spills
    exact returned ⟨fuel, v, kept.trans regs, answer, reached⟩ saved
      (fun i lo hi => spills i (by omega) hi)
  rw [writeValue, if_pos dst]
  apply paid.pushBank (xs := xs) address control writerCode entry space arena apart gap
    enough changes state (by omega) stack request ⟨_, next⟩ resume
  intro bank desc first _ _ _ _ i dest safe
  apply call.value.keep
  intro j lo hi
  have away : PushOp.Outside desc lengths i dest xs.length j := by
    rcases source (by omega) with rom | wire
    · exact safe.rom j (by omega) (by omega)
    exact safe.wire j (by omega) (by omega)
  have := space.wire
  have := space.rom
  have := source (by omega)
  exact (PushOp.lengthRAM.keep away.1).trans (PushOp.saved.keep stack.room
    (by unfold PushOp.base; omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
