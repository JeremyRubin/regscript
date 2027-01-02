import WalkExecInitialModel
import WalkExecInitialState
import WalkExecAllValueWriter

/-! An initial SHA-256 state has an assigned encoded ID, a forty-byte
  source in read-only memory and no additional charge. The common writer
  handles both the register and bank destinations. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {policy pos writer lengths storage : Nat}
  {k : Scope} {b : UInt8} {args rest : Bytes} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}

theorem initialStep
    (constant : ConstantCode e.text e.start policy)
    (code : InitialState.Code (loadLinked e.text 0) e.start writer)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (origin : e.addr = dataAddress) (image : e.bytes = rodata)
    (write : ValueWriter e lengths storage (Extensions.services ctx host) defs writer)
    (selected : Extensions.opcode b (args ++ rest) = some .initial)
    (read : Extensions.Opcode.initial.frame (b.toNat%16) (args ++ rest) = some (.op args rest)) :
    OrdinaryStep e (Cells e lengths storage) (Extensions.services ctx host) defs k pos b args rest := by
  obtain ⟨tag, rfl, low, high, family, chosen⟩ := InitialState.shape selected read
  intro st s a z work calls cursor w paid
  have state := paid.op.state
  have head := Suspended.rest_after paid.before.head
  have first := paid.op.hit
  rw [Scope.afterByte paid.before.head] at state head first
  obtain ⟨caller, input⟩ := paid.op.call.active paid.op.args entry state.driver
  rw [head] at input
  let id := UInt8.ofNat (tag.toNat - 40)
  have eq : id.toNat = tag.toNat - 40 := by
    rw [show id.toNat = (tag.toNat - 40) % 256 from rfl, Nat.mod_eq_of_lt (by omega)]
  have row : id.toNat - 16 = tag.toNat - 56 := by omega
  obtain ⟨u, t, m, n, h, more, called⟩ := code.enter constant caller first input
    paid.op.call.execute (by simp [Scope.reader]; omega) family ⟨low,high⟩ eq
  have := paid.op.args.sp
  have := paid.op.call.reader
  have writes : VisitWrites e.v m z := fun i sp pos => h.same i (by omega) (by omega)
  have updated := paid.constantState entry writes more
  have bound := exec_initial_rom.1
  rw [← image] at bound
  have rom := updated.rom.toRodata
  rw [origin] at rom
  have call : WriteCall e s t m writer (e.start+6501) (b.toNat%16) (InitialState.pointer id)
      (InitialState.bytes rodata (id.toNat-16)) := by
    refine ⟨h.fits caller called, h.link, h.machine.trans paid.op.call.machine, h.dst, h.ptr,
      h.size.trans (InitialState.length ..).symm, ?_, n, called⟩
    rw [← image]
    exact InitialState.borrow rom bound (by omega)
  have sp := h.sp
  have depth : InitialState.layout.bottom w + 16 = base w := InitialState.layout.top caller
  have := caller.top
  have fits : (InitialState.bytes rodata (id.toNat-16)).length ≤ 520 := by
    rw [InitialState.length]; decide
  have clean : {dispatchState st with code := []} = dispatchState st := by
    rw [← (show (dispatchState st).code = [] from paid.data.2.clean)]
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  rw [InitialState.execute ctx host k.ids pos (dispatchState st) chosen ⟨low,high⟩,
    ← row, writeValue.store _ _ _ fits, clean]
  refine write (args := [tag]) (rest := rest) (cost := 0) paid call
    (fun i area pos _ => writes i (by omega) pos) (by rw [free]; exact updated)
    ⟨by omega, by omega⟩ ?_ fits (Nat.zero_le _) ?_
  · intro _
    right
    left
    rw [InitialState.length, origin]
    unfold InitialState.pointer dataAddress
    omega
  intro back r ok result spills same
  obtain ⟨_, _, held, value, out⟩ := result
  obtain ⟨_, _, frame, status, next⟩ := h.finish code constant caller held
    (fun i lo hi => same i lo (by omega)) out
  obtain ⟨_, _, reader⟩ := constant.read
  obtain ⟨_, _, restored, done, last⟩ := reader.tail.exit_.packed next frame
  have kept : Restores w _ := fun i _ quiet => restored i quiet
  have outer := paid.op.frame.keepAboveReturns (a := r) (fun i lo hi =>
    (spills i (.inr ⟨lo,hi⟩)).trans (writes i (by omega) (by omega)))
  rw [status, value] at done
  exact ⟨_, _, last, paid.op.args.restored kept last, outer.steady (.ofRestores kept),
    paid.op.call.toExecRegs.after kept, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
