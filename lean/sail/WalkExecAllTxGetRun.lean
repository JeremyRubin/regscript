import WalkExecAllTxGetWrite
import WalkExecAllSegmentInput
import WalkExecAllServiceRun

namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp.TxGet

theorem BaseHandler.txRun
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : ExtensionOp.TxGet.Code (loadLinked e.text 0) ext word writer)
    (resolve : ExtensionOp.Word.Code (loadLinked e.text 0) word sites.byte sites.source)
    (back : address (word+17) < 2^64)
    (write : StepWriter e lengths storage writer)
    (data : TransactionData e svc)
    (table : ∃ ptr, readLE a 8 (e.v 10+8) = ptr ∧ ServiceTable e svc a ptr)
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+81) w t u (u 20))
    (flag : rv.ltU (u 10) 7 = indexFlag (u 20))
    (shape : args = suffix (u 20) sel []) :
    Link.ThroughTransaction e.text e.domain svc.transaction
      (Done e.text e.domain t (e.start+154) ext
        (TxStore e lengths storage k (pos+args.length) rest b st calls cursor w t)
        (result svc.transaction (SourceOp.value st.registers st.banks k.ids.head?) (u 20) sel)) s := by
  obtain ⟨_,hit⟩ := h.hit
  have rd : u 18 = t 11 := h.rd
  have state : u 8 = e.v 10 := h.state.trans h.machine
  have := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.sp
  have := h.frame.stack.top
  have := h.reader
  have := h.rd
  have := handler.ctrl.entry.top
  have := handler.ctrl.entry.high
  have := handler.ctrl.entry.machine
  have := handler.ctrl.entry.room
  have := handler.space.room
  have := handler.space.wire
  have bound : e.activation.origin e.dir + (pos+(args++rest).length) ≤ e.program.length :=
    h.ready.state.driver.bounds.2
  obtain ⟨header,wire,input⟩ := h.ready.segmentRead handler.ctrl.entry h.reader
  have joined : suffix (u 20) sel rest = args++rest := by
    rw [shape]
    unfold suffix
    split <;> rfl
  have stream : OperandReader (u 18) (e.caller 11+e.activation.origin e.dir)
      (pos+(args++rest).length) m (suffix (u 20) sel rest) := by
    rw [joined,h.rd]
    exact input
  have words := handler.extensionWords (machine := u 8) (rd := u 18)
    (lo := u 2-48) (hi := u 2+1256) resolve back h.ready state
    (rd.trans h.reader) (by omega) (by omega)
  have headerInfo : Reader e.domain u (e.caller 11+e.activation.origin e.dir)
      (pos+(args++rest).length) :=
    ⟨by change u 8 + 352 ≤ 2^64; omega, by rw [rd]; exact header, wire, by omega, by omega⟩
  obtain ⟨ptr,src,access,valid⟩ := h.txAccess handler data table headerInfo sel
  exact code.execute handler.move.image hit flag h.frame (by omega)
    ⟨by omega,fun i lo hi => handler.segmentMapped i (by omega) (by omega)⟩ headerInfo stream words access
    (fun _ same _ => h.txFailure same)
    (fun _ _ _ _ value same after invoke =>
      h.txCommit handler write (valid _ value) same after invoke)

theorem BaseHandler.txReturn {value : Option Bytes}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (run : Link.ThroughTransaction e.text e.domain svc.transaction
      (Done e.text e.domain t (e.start+154) ext
        (TxStore e lengths storage k pos rest b st calls cursor w t) value) s) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage))
        (Extensions.services svc.txContext host) defs) s
      (value.bind (writeValue st b)) (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  refine run.services.map ?_
  rintro cpu ⟨_,r,z,ok,frame,status,hit,caller,flag,state⟩
  rw [flag] at status
  cases eq : value.bind (writeValue st b) with
  | none =>
    rw [eq] at status state
    exact handler.extensionReject layout caller frame status hit state
  | some next =>
    rw [eq] at status state
    obtain ⟨_,ready⟩ := state
    exact handler.extensionAccept layout caller frame status hit ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
