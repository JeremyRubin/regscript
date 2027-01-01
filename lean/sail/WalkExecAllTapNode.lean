import WalkExecAllTapSource

/-! Enter the nested helper and follow the selector byte into the resident source reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {b kind : UInt8} {work : Work} {calls : UInt32} {bs args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {v q r : Registers} {src id sel : UInt8} {p start word sha : Nat} {xs : Bytes}
open ExtensionOp

theorem BaseHandler.tapFirst
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (route : Tap.Route (loadLinked e.text 0) ext start)
    (code : Tap.Code (loadLinked e.text 0) start sites.byte sites.operand word sha writer)
    (ready : WriteState e lengths storage k pos (src::rest) st m work calls cursor)
    (caller : TapCaller e w t v b m)
    (stack : Tap.Stack e.domain v (ext+408))
    (hit : Link.AtPC e.text e.domain s fuel start v m) :
    TapNodeRead e s w t v ext start lengths storage k (pos+1) rest b st work calls cursor
      (tapNode st k.ids.head? src) := by
  have entry := handler.ctrl.entry
  have image := handler.move.image
  have sp := caller.caller.inner.top.trans caller.caller.args.sp
  have := caller.frame.sp
  have := caller.frame.stack.top
  have := stack.top
  have := caller.reader
  let y := put (Tap.setupRegs rv (put v 2 (Tap.base v))) 1 (address (start+20))
  obtain ⟨frame, dst, mac, reader, machine, rd, out, called⟩ := code.enter image hit stack
  have live : TapLive e v y (ext+408) (Tap.saved v m) := ⟨frame, mac, dst, reader⟩
  have pushed := ready.scratch (z := Tap.saved v m) entry handler.space handler.arena handler.origin
    (fun i far => Tap.saved.keep stack.room (by omega))
  obtain ⟨header, wire, input⟩ := pushed.segmentRead entry caller.reader
  obtain ⟨q, held, target, tag, result, step⟩ := handler.move.move.reader.enter
    image called (by rw [rd]; exact header) wire (sel := src) (bs := rest) (by rw [rd]; exact input)
  rw [rd] at step
  let z := OperandReader.advance (v 11) (pos+(src::rest).length) (src::rest) 1 (Tap.saved v m)
  have same (i : Nat) (far : i < v 11+16 ∨ v 11+24 ≤ i) : z i = Tap.saved v m i :=
    store_outside _ _ _ _ _ far
  have saved := caller.keep (a := z)
    (fun i area => (same i (by omega)).trans (Tap.saved.keep stack.room (by omega)))
    (fun i lo hi => (same i (by omega)).trans (Tap.saved.keep stack.room (by omega)))
  exact handler.tapSource layout route code (pushed.segmentAdvance handler caller.reader) saved
    (live.keep held (fun i lo hi => same i (by omega)))
    ((target.trans machine).trans caller.machine) tag (result.trans out) (held 1 rfl) step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
