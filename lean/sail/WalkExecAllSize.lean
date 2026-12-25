import WalkExecAllSizeModel
import WalkExecSizeCall
import WalkExecAllSizeWrite
import WalkExecAllNot

/-! SIZE reads the decoded program length for selector 15. A normal
  operand costs no extra work, including when it comes from a bank. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {lengths storage pos : Nat} {b sel : UInt8}
  {rest : Bytes} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader byte operand source word writer cell : Nat}

private theorem SizeEffects.result (model : SizeEffects effects e.program.length)
    (st : State) (family : b.toNat / 16 = 11) (clean : st.code = []) :
    effects.ordinary k.ids pos b [11,sel] st =
      (if sel = 15 then some e.program.length
       else (SourceOp.value st.registers st.banks k.ids.head? sel).map List.length).bind
        (fun n => writeValue st b (ReleaseWords.word n)) := by
  rw [model _ _ _ _ st family clean]
  split
  · rfl
  cases SourceOp.value st.registers st.banks k.ids.head? sel <;> rfl

theorem Control.packedSize (ctrl : Control e (Cells e lengths storage))
    (address : e.addr = 0x1b078)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (dispatch : MoveCode e.text e.start byte policy)
    (linked : PolicyOp.Size.Linked e.text e.bytes e.addr policy operand source word)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked e.text 0) source)
    (put : PolicyOp.WriteWord.Code (loadLinked e.text 0) word writer)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (length : readLE e.initial 8 (e.v 10+88) = e.program.length)
    (model : SizeEffects effects e.program.length)
    (write : ValueWriter e lengths storage effects defs writer)
    (family : b.toNat / 16 = 11) :
    PaidStep e (invariant e (Cells e lengths storage)) effects defs k pos b (11::sel::rest)
      (effects.ordinary k.ids pos b [11,sel])
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+2) rest) := by
  intro st s a z work calls cursor w paid
  have step := paid.op
  have changes := paid.writes.control.range
  have reads : OperandReads e.text e.domain e.v z st.registers st.banks :=
    OperandReads.keep (ctrl.reads paid.data.2) changes
  have size : readLE z 8 (e.v 10+88) = e.program.length := by
    have := ctrl.entry.top
    have := ctrl.entry.high
    have := ctrl.entry.machine
    refine (read_same _ _ ?_).trans length
    intro i lo hi
    exact (changes i (by omega) (by omega) (by omega) (by omega)).trans
      (paid.before.metadata.pointer i (.inr (.inr ⟨by omega, hi⟩)))
  rw [address] at step code linked
  have run := step.sizeCall code dispatch linked move access ctrl.entry space
    (Suspended.rest_after paid.before.head) reads family size
  rw [paid.writes.ordinal ctrl.entry, paid.before.walk.2.ordinal paid.before.idle] at run
  rw [SizeEffects.result (e := e) (k := k) (pos := pos) (sel := sel) model
    (dispatchState st) family paid.data.2.clean]
  change Run _ _ ((if sel = 15 then some e.program.length
    else (SourceOp.value st.registers st.banks k.ids.head? sel).map List.length).bind
      (fun n => writeValue (dispatchState st) b (ReleaseWords.word n))) _
  cases found : (if sel = 15 then some e.program.length
    else (SourceOp.value st.registers st.banks k.ids.head? sel).map List.length) with
  | none =>
    rw [found] at run
    exact Link.ThroughMemory.done (paid.before.reject (FailedRange.prepend changes run))
  | some n =>
    simp only [found] at run
    obtain ⟨m, r, t, read, state, saved, args, spills, hit⟩ := run
    rw [← address, Scope.packedCursor paid.before.head] at state
    rw [← address] at code
    obtain ⟨p, u, written, next, call, sp, returned⟩ :=
      sizeWrite hit saved (args.top.trans saved.args.sp) (args.machine.trans saved.call.machine)
        args.dst spills state ctrl.entry space address code put
    have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by
      simp [bodyCost]
    have len : (ReleaseWords.word n).length = 8 := by simp [ReleaseWords.word]
    rw [Option.bind_some]
    refine write (args := [11,sel]) (rest := rest) (cost := 0) paid call
      (written.trans read) (by rw [free]; exact next) sp ?_ (by omega) (Nat.zero_le _) returned
    intro _
    exact .inl ⟨Nat.le_refl _, by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
