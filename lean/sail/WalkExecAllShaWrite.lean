import WalkExecAllShaRecord
import WalkExecAllShaModel
import WalkExecAllServiceRun

/-! Call the linked writer with the digest or continuation. Both
  register and bank destinations return through the common extension
  epilogue after their final status is known. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha

variable {v : Registers} {sha : Nat} {svc : Link.Services} {f : Fields} {raw out : Bytes}
  {parts : List Bytes} {effects : ReleaseControl.Effects State}
theorem BaseHandler.streamWrite
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (finish : Stream.FinishCode (loadLinked e.text 0) ext sha writer)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest
      {st with remaining := st.remaining - streamCost f raw parts} m
      (bodyCost work (streamCost f raw parts)) calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10) (dst : t 13 = b.toNat%16)
    (current : StreamOutput e t v m f raw parts out)
    (hit : Link.AtPC e.text e.domain s fuel (ext+519) v m)
    (encoding : Encoding args f)
    (ok : Sha.result raw parts (streamFinal f) f.framed = some out) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue (streamCharged f raw parts st) b (streamOutput f out))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  obtain ⟨saved, bytes, limit, q, n, atWrite, frame, mac, dest, size⟩ :=
    current.record handler finish caller machine hit encoding ok
  let a := hashReceipt e.v m 1 (streamBlocks f raw parts)
  let u := put (writeRegs rv q) 1 (address (ext+111))
  have image := handler.move.image
  have call := (atWrite.then_tail image (by decide) (finish.write rv q)).then_tail
    image (by decide) (RV64.Replay.direct_call finish.writeCall _)
  have live : ExtensionOp.Frame e.domain t u (e.start+154) a := by
    unfold u writeRegs
    iterate 4 refine ExtensionOp.Frame.put ?_ _ _ (by decide)
    exact frame
  have := caller.inner.top.trans caller.args.sp
  have := frame.stack.top
  have := live.sp
  have invoke : WriteCall e s u a writer (ext+111) (b.toNat%16) (ExtensionOp.base t+17)
      (streamOutput f out) := by
    refine ⟨PolicyOp.Size.AtWord.fits call frame.stack.fits ?_, rfl, ?_, ?_, ?_, size,
      bytes, _, call⟩
    · intro i other
      exact live.fixed i (by simp [volatile]; omega) (by omega) (by simp [ExtensionOp.slots]; omega)
    · change rv.plus (q 8) 0 = _
      rw [mac, ← machine]
      exact Nat.mod_eq_of_lt (frame.stack.fits 10)
    · change rv.plus (q 9) 0 = _
      rw [dest, ← dst]
      exact Nat.mod_eq_of_lt (frame.stack.fits 13)
    change rv.plus (q 2) 17 = _
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by have := frame.stack.fits 2; omega)
  have source : WriterSource e u (ExtensionOp.base t+17) (streamOutput f out) :=
    fun _ => .inl (by omega)
  have updated := ready.hashed handler 1 (streamBlocks f raw parts)
  apply Run.services
  apply WriteOutcome.finish (write updated invoke (by omega) source (by omega)) handler.control
    handler.ctrl.entry
  intro back r ok returned spills kept
  obtain ⟨_, y, fixed, status, done⟩ := returned
  have exit := live.keep fixed (a := r) (fun i lo hi => kept i (by omega) (by omega))
  have resume := handler.extensionStatus layout (saved.keep spills) exit
    (done.then_tail image (by decide) (finish.done y))
  rw [status] at resume
  exact resume

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
