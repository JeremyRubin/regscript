import WalkExecAllAluModel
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

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z h m : RAM} {lengths storage slots pos cursor : Nat} {b tag sel op fmt : UInt8}
  {work : Work} {calls : UInt32} {args tail rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy take reader writer cell : Nat} {effects : ReleaseControl.Effects State}
  {defs : List Routine}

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

theorem BaseHandler.packedSize {word : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (unary : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (linked : PolicyOp.Size.Linked e.text e.bytes e.addr policy sites.operand sites.source word)
    (put : PolicyOp.WriteWord.Code (loadLinked e.text 0) word writer)
    (length : readLE e.initial 8 (e.v 10+80) = e.program.length)
    (model : SizeEffects effects e.program.length)
    (write : ValueWriter e lengths storage effects defs writer)
    (entered : UnaryEntry e policy k (pos+1+args.length) b 11 sel fmt rest s z
      (Batch.unitCost work) (calls+1) w)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos (policyHeader b) [11,sel] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have run := handler.sizeCall unary linked length entered paid
  rw [SizeEffects.result (e := e) (k := k) (pos := pos) (sel := sel) model
    (dispatchState st) (policyHeader_fields b).1 paid.data.2.clean]
  simp only [writeValue_header]
  change Run _ _ ((if sel = 15 then some e.program.length
    else (SourceOp.value st.registers st.banks k.ids.head? sel).map List.length).bind
      (fun n => writeValue (dispatchState st) b (ReleaseWords.word n))) _
  cases found : (if sel = 15 then some e.program.length
    else (SourceOp.value st.registers st.banks k.ids.head? sel).map List.length) with
  | none =>
    rw [found] at run
    exact Link.ThroughMemory.done run
  | some n =>
    simp only [found] at run
    obtain ⟨m, r, t, read, state, saved, callArgs, spills, hit⟩ := run
    obtain ⟨p, u, written, next, call, sp, returned⟩ :=
      sizeWrite unary hit saved (callArgs.top.trans saved.args.sp) (callArgs.machine.trans saved.call.machine)
        callArgs.dst spills state handler.ctrl.entry handler.space handler.origin handler.control put
    have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by
      simp [bodyCost]
    have len : (ReleaseWords.word n).length = 8 := by simp [ReleaseWords.word]
    rw [Option.bind_some]
    refine write (args := args) (rest := rest) (cost := 0) paid call
      (written.trans read) (by rw [free]; exact next) sp ?_ (by omega) (Nat.zero_le _) returned
    intro _
    exact .inl ⟨Nat.le_refl _, by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
