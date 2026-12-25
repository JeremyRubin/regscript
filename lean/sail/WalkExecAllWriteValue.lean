import WalkExecAllWriteRegisterStep
import WalkExecAllPushRun

/-! Discharge the shared write for a source on the caller's stack,
  in the program, in the linked table, or in the input stream. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge

variable {e : Main} {lengths storage slots writer cell push policy take reader : Nat}
  {l : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem StepWriter.run
    (store : PolicyOp.Move.Writer (loadLinked e.text 0) writer cell)
    (route : PushOp.Route (loadLinked e.text 0) writer push)
    (writerCode : PushOp.Code (loadLinked e.text 0) push)
    (image : Link.Image e.text)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (address : e.addr = 0x1b078) (width : e.width = 520) :
    StepWriter e lengths storage writer := by
  intro k pos rest st m work calls cursor s u pc b p xs ready call sp source fits
  by_cases small : b.toNat%16 < 15
  · exact call.registerStep ready sp source fits image store entry space arena apart address width small
  have dst : b.toNat%16 = 15 := by omega
  obtain ⟨_, hit⟩ := call.hit
  have machine := call.machine.trans entry.machine
  obtain ⟨t, kept, request, next⟩ := route.run store.route image hit call.link
    (call.dst.trans dst) (by rw [machine]; exact entry.room)
    (fun i lo hi => entry.mapped i (by omega) (by omega))
    (by rw [call.machine]; exact ready.state.budget.pool)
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
  rw [writeValue, if_pos dst]
  refine Link.ThroughMemory.map (ready.pushBank (xs := xs) address image writerCode entry
    space arena apart gap (by omega) stack request ⟨_, next⟩ ?_) ?_
  · intro bank desc first _ decl data allowed i dest safe
    apply call.value.keep
    intro j lo hi
    have live : xs.length ≠ 0 := by omega
    have := source.outside entry space address sp live
    refine Eq.trans ?_ (PushOp.saved.keep stack.room (by unfold PushOp.base; omega))
    rcases source live with localSpan | rom | wire | stream | digest | ⟨rom, _, _, _, _, old, pointer⟩
    · exact PushOp.lengthRAM.keep (safe.stack j (by omega) (by omega)).1
    · exact PushOp.lengthRAM.keep (safe.rom j (by omega) (by omega)).1
    · exact PushOp.lengthRAM.keep (safe.wire j (by omega) (by omega)).1
    · obtain ⟨byte, away⟩ := stream j lo hi
      exact safe.caller _ _ (fun _ outside => PushOp.lengthRAM.keep outside.1) j byte away
    · exact PushOp.lengthRAM.keep (safe.machine j (by omega) (by omega)).1
    have free := allowed.1
    rw [data.capacity] at free
    exact PushOp.lengthRAM.keep (pointer.pushHeader old ready.cells address rom decl
      (SourceOp.wrapped.small data.row.cursor free) safe lo hi)
  rintro back ⟨r, ⟨fuel, v, regs, answer, reached⟩, spills, same, outcome⟩
  exact ⟨r, ⟨fuel, v, kept.trans regs, answer, reached⟩, spills,
    fun i lo hi => same i (by omega) hi, outcome⟩

theorem StepWriter.value
    (write : StepWriter e lengths storage writer)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width) :
    ValueWriter e lengths storage effects defs writer := by
  intro k pos b args rest st start s a z work calls cursor w m pc u p xs cost
    paid call read state sp source fits enough returned
  have changes : ReadStep e.v m a :=
    read.trans (fun i stack pos fee => paid.writes i (by omega) pos fee)
  have ready := paid.writeState (args := args) (rest := rest) entry space arena enough changes state
  exact WriteOutcome.finish (write (b := b) ready call sp source fits) control entry returned

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
