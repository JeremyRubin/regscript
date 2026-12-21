import RegScript.Nano.Payload.Cursor
import RegScript.Nano.Payload.Write
import RegScript.Nano.Control.AtomBytes
import RegScript.Nano.Mounted.Depth

import RegScript.Nano.Segments.ReadSource

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeWalk ControlBranch

private abbrev cs := RawSpend.cells

/-- READ on the mounted interpreter consumes the original witness bytes,
including inside a called routine or nested repeat. -/
theorem readAtom (i : Input s extra) (e : ReleaseHost.Envelope) (auth : PresentedFrame.observe s
    ((PresentedAdmission.authenticated s).get i.admission)=some e) (wire : e.stream=i.stream) (cap : i.stream.length<2^64)
    (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra))
    (st : ReleaseMachine.State) (old : holds i refs os f st) (host : ReleaseMachine.Host)
    (h width : UInt8) (pc len w ifs offset : Nat) (family : h.toNat/16=0)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [width]))
    (borrow : ∀ slot,i.borrowed=some slot →
      before slot (MountedSeed.store s extra) ∧ before slot (PresentedExecution.ports s cs extra).scratch ∧ before slot (ports s extra).streamPosition) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra)
      (PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [width] st) := by
  let p := PresentedExecution.ports s cs extra
  let dst : Fin 16 := ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩
  obtain ⟨size,ins⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using ins 0 (by simp)
  have operand : octet f (fun j => p.source.pin (p.code (pc+1) j))=width := ins 1 (by simp)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ _ _ head (by omega)]
  delta PresentedWalk.arms
  simp only [PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,WalkPayload.plan,family,
    if_neg (by decide : ¬0=12),if_neg (by decide : ¬0=10)]
  have wide : w=2 := size
  rw [wide]
  let pos := streamAt s extra f
  have inside := old.1.atStream
  have valid : pos≤p.length := by change pos≤s.stream;rw [←i.streamSize];exact inside
  rw [WalkPayload.readAt p (by decide) dst pc f width operand pos rfl valid,WalkPayload.readSource host os offset h width st family]
  have suffix : st.stream=i.stream.drop pos := old.1.stream
  have length : st.stream.length=i.stream.length-pos := by rw [suffix,List.length_drop]
  by_cases fits : width.toNat>0 ∧ pos+width.toNat≤i.stream.length
  · have take : width.toNat>0 ∧ pos+width.toNat≤p.length := ⟨fits.1,by change pos+width.toNat≤s.stream;rw [←i.streamSize];exact fits.2⟩
    rw [if_pos take,if_pos (by omega)]
    let next := pos+width.toNat
    let g := p.cursor.put f (fun j => next.testBit j.val)
    let t := {st with code:=[],stream:=i.stream.drop next}
    have moved := consumeTo i refs os f {st with code:=[]} (framedCode i refs os f st old []) next fits.2 (by omega) (fun slot h => (borrow slot h).2.2)
    have encoded := witnessBytes i e auth wire refs os g t moved
    have bounded : width.toNat≤520 := by have := width.toNat_lt;omega
    have stored := payloadWrite i refs os g t moved dst (LiteralRow.pins p.stream pos width.toNat) ((i.stream.drop pos).take width.toNat)
      (LiteralRow.pins_eq p.stream (p.source.get g) i.stream encoded pos width.toNat bounded fits.2)
      (by simp;omega) (fun slot h => ⟨(borrow slot h).1,(borrow slot h).2.1⟩)
    simpa only [suffix,List.drop_drop] using stored
  · rw [if_neg (by change ¬(width.toNat>0 ∧ pos+width.toNat≤s.stream);rw [←i.streamSize];exact fits),if_neg (by omega)]
    exact .none

end RegScript.NanoBase.MountedTrace
