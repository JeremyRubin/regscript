import WalkExecAllTrimReturn
import WalkExecAllSegmentInput

/-! Complete the linked TRIM instruction for both encodings. The
  high-bit encoding requires no selector bytes, including at the
  end of the program. -/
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

theorem BaseHandler.trim {trim : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (route : ExtensionOp.Trim.Route (loadLinked e.text 0) ext trim)
    (code : ExtensionOp.Trim.Code (loadLinked e.text 0) trim word)
    (resolve : ExtensionOp.Word.Code (loadLinked e.text 0) word sites.byte sites.source)
    (back : address (word+17) < 2^64)
    (tag : b = 0x5f)
    (fields : Extensions.Opcode.trim.frame (b.toNat%16) (args++rest) = some (.op args rest))
    (entry : ExtensionEntry e lengths storage k (pos+1) (args++rest) b st s a m work calls cursor
      (ext+69) w t u) :
    Run (e.model (invariant e (Cells e lengths storage)) (Extensions.services ctx host) defs) s
      ((Extensions.services ctx host).ordinary k.ids pos b args st)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  subst b
  obtain ⟨region, sel, last, rfl⟩ := trimFields fields
  rw [List.cons_append] at entry
  obtain ⟨q, c, current, raw⟩ := entry.trimTag handler simple
  obtain ⟨_, hit⟩ := current.hit
  let v := ExtensionOp.Trim.entry q ext region
  have sp : v 2 = q 2 := rfl
  have readerEq : v 11 = t 11 := current.rd
  have state : q 8 = e.v 10 := current.state.trans current.machine
  have := current.caller.inner.top.trans current.caller.args.sp
  have := current.frame.sp
  have := current.frame.stack.top
  have := current.reader
  have := current.rd
  have := handler.ctrl.entry.top
  have := handler.ctrl.entry.high
  have := handler.ctrl.entry.machine
  have := handler.ctrl.entry.room
  have := handler.space.room
  have := handler.space.wire
  let tags := ExtensionOp.Trim.suffix region sel last []
  have bound : e.activation.origin e.dir + (pos+1+1+(tags++rest).length) ≤ e.program.length :=
    current.ready.state.driver.bounds.2
  obtain ⟨header, wire, input⟩ := current.ready.segmentRead handler.ctrl.entry current.reader
  have joined : ExtensionOp.Trim.suffix region sel last rest = tags++rest := by
    unfold tags ExtensionOp.Trim.suffix
    split <;> rfl
  have data : OperandReader (q 18) (e.caller 11+e.activation.origin e.dir) (pos+1+1+(tags++rest).length) c (ExtensionOp.Trim.suffix region sel last rest) := by
    rw [joined, current.rd]
    exact input
  obtain ⟨first, cap, count, row⟩ := current.trimRow (id := (region &&& 63).toNat)
    handler sp readerEq
  have words := handler.extensionWords (machine := v 10) (rd := v 11)
    (lo := v 2-96) (hi := v 2) resolve back current.ready state
    (readerEq.trans current.reader) (by omega) (by omega)
  have headerInfo : ExtensionOp.Trim.Reader e.domain v (e.caller 11+e.activation.origin e.dir)
      (pos+1+1+(tags++rest).length) :=
    ⟨by change q 8 + 352 ≤ 2^64; omega, by rw [readerEq]; exact header, wire, by omega, by omega⟩
  obtain ⟨_, returned, z, frame, status, done, writes⟩ := route.run code handler.move.image hit
    current.frame raw (first := first) (cap := cap) (count := count) (by omega)
    (fun i lo hi => handler.segmentMapped i (by omega) (by omega))
    (by omega) (by omega) (by unfold poolBase; omega) (handler.extensionPool current.ready.cells state)
    data rfl (fun inside => (row inside).2) words headerInfo
  have agree := trimModel ctx host k.ids pos region sel last st first cap count
    current.ready.cells.clean (fun inside => (row inside).1)
  rw [List.length_cons, show pos+1+(tags.length+1) = pos+1+1+tags.length by omega]
  exact handler.trimReturn layout current sp readerEq (fun inside => (row inside).2.1)
    agree frame status done writes

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
