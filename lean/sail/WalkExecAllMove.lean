import WalkExecAllMoveStep
import WalkExecAllValueWriter
import WalkExecMovePush
import WalkExecAllOrdinarySteps

/-! MOVE resolves its source once, then pays for its width and calls
  the shared value writer. The destination may be a resident register,
  a shadow register or the first bank. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots pos : Nat} {k : Scope} {b sel : UInt8} {rest : Bytes}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader byte operand source writer cell : Nat}

private theorem moveModel {st : State}
    (copy : CopyEffects effects) (push : PushEffects effects)
    (family : b.toNat / 16 = 11) (clean : st.code = [])
    (fits : ∀ xs, SourceOp.value st.registers st.banks k.ids.head? sel = some xs → xs.length ≤ 520) :
    effects.ordinary k.ids pos b [0x15,sel] st =
      (SourceOp.value st.registers st.banks k.ids.head? sel).bind fun xs =>
        if VM.units xs.length ≤ st.remaining then
          writeValue {st with remaining := st.remaining-VM.units xs.length} b xs
        else none := by
  by_cases small : b.toNat%16 < 15
  · rw [copy k.ids pos b sel _ st family small rfl fits clean]
    simp only [writeValue, if_neg (Nat.ne_of_lt small), meteredCost, Nat.add_zero]
  have last : b = 0xbf := UInt8.toNat_inj.mp (show b.toNat = 191 by omega)
  subst b
  rw [push, moveToBank.eq _ _ st clean]
  rfl

theorem ValueWriter.move
    (write : ValueWriter e lengths storage effects defs writer)
    (ctrl : Control e (Cells e lengths storage)) (address : e.addr = 0x1b4f0)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (dispatch : MoveCode e.text e.start byte policy)
    (linked : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (rom : 0x1b844 ≤ 0x1b4f0+e.bytes.length)
    (copy : CopyEffects effects) (push : PushEffects effects) (family : b.toNat / 16 = 11) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [0x15,sel] rest := by
  intro st s a z work calls cursor w paid
  have op := paid.op
  have head := paid.before.head
  change (k.reader e.activation e.dir pos (b::0x15::sel::rest)).rest e.program = b::0x15::sel::rest at head
  have tail := Suspended.rest_after head
  have writes := paid.writes.control.range
  have reads : OperandReads e.text e.domain e.v z st.registers st.banks :=
    OperandReads.keep (ctrl.reads paid.data.2) writes
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  have ordinal := (paid.writes.ordinal ctrl.entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  have fits (xs : Bytes)
      (read : SourceOp.value (dispatchState st).registers (dispatchState st).banks k.ids.head? sel =
        some xs) : xs.length ≤ 520 :=
    paid.data.2.sourceBound arena _ _ _ read
  rw [moveModel (k := k) (st := dispatchState st) copy push family paid.data.2.clean fits]
  rw [address] at op code
  cases value : SourceOp.value (dispatchState st).registers (dispatchState st).banks k.ids.head? sel with
  | none =>
    have fail := op.missingMove code dispatch linked access ctrl.entry space reads family
      (by rw [ordinal]; exact value) tail
    exact Link.ThroughMemory.done (paid.before.reject (fail.prepend writes))
  | some xs =>
    rw [Option.bind_some]
    split
    · rename_i enough
      have spans : ReadsPointer e.text e.domain e.v z sel xs
          (SourcePointer e a lengths storage st xs) :=
        paid.data.2.resolve ctrl.entry space rom arena gap endPtr writes ordinal value
      obtain ⟨t, u, m, ptr, pointer, ready, changed, state⟩ :=
        op.writeMove dispatch linked access ctrl.entry space spans family (balance ▸ enough) tail
      obtain ⟨first, arg⟩ := Scope.readByte head
      obtain ⟨kind, last⟩ := Scope.readByte arg
      simp only [List.cons_append, List.nil_append] at state
      rw [first, kind, (Scope.readByte last).1, ← address] at state
      have sp := ready.inner.sp
      have := ready.stack
      have := space.room
      unfold PolicyOp.base at sp
      obtain ⟨_, hit⟩ := ready.hit
      have stack := ready.inner.cellStack hit (by unfold PolicyOp.base; omega)
        (fun i lo hi => ctrl.entry.stack i (by unfold PolicyOp.base at lo; omega)
          (by unfold PolicyOp.base at hi; omega))
      have call : WriteCall e s u m writer (policy+771) (b.toNat%16) ptr xs :=
        ⟨stack.fits, ready.inner.link, ready.machine, ready.dest, ready.inner.ptr,
          ready.inner.len, ready.inner.value, ready.hit⟩
      refine write (args := [0x15,sel]) (rest := rest) (cost := VM.units xs.length) paid call changed state
        ⟨by omega, by omega⟩ (pointer.writerSource paid.data.2 rom) (fits xs value) enough ?_
      rintro back r ok ⟨_, _, kept, result, resume⟩ spills same
      apply ready.outer.packedPolicyStatus code.effect spills
      exact linked.move.handler.finish linked.move.entry.toLayout linked.image resume
        (ready.inner.toFrame.keep kept (fun i lo hi =>
          same i (by rw [ready.inner.sp]; omega) (by omega))) result
    · rename_i short
      have fail := op.shortMove (xs := xs) code dispatch linked access ctrl.entry space reads
        family (by rw [ordinal]; exact value)
        (by rw [← balance]; exact Nat.lt_of_not_ge short) tail
      exact Link.ThroughMemory.done (paid.before.reject (fail.prepend writes))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
