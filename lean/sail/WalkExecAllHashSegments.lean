import WalkExecAllHashEntry
import WalkExecAllSegmentEnter
import WalkExecAllSegmentDecode

/-! HASH and CHAIN share a descriptor array. They keep different count
  words below the array and leave the remaining caller slots intact. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

structure HashSlots (e : Main) (v u : Registers) (slot : Nat) : Prop
    extends SegmentArgs e u where
  sp : u 2 = HashOp.base v
  buffer : u 12 = HashOp.base v+168
  dest : u 13 = HashOp.base v+slot
  endCount : slot+8 ≤ 168

theorem BaseHandler.hashSegments
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos (tags++rest) st m work calls cursor)
    (frame : HashOp.Active e.domain v u (e.start+356) m)
    (link : u 1 = address pc) (machine : u 10 = v 10) (readerEq : u 11 = v 11)
    (buffer : u 12 = HashOp.base v+168) (dest : u 13 = HashOp.base v+slot)
    (lower : slot+8 ≤ 168) (count : u 14 = tags.length)
    (hit : Link.AtPC e.text e.domain s fuel start u m) :
    HashSlots e v u slot ∧
    SegmentReturn e s u pc lengths storage k (pos+tags.length) rest m calls cursor
      (SegmentOp.decode k.ids.head? tags st) := by
  have sp := frame.sp
  have := frame.stack.top
  have := abi.sp
  have args : SegmentArgs e u := by
    refine ⟨machine.trans abi.machine, readerEq.trans abi.reader, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try unfold SegmentOp.base
    all_goals omega
  have fits := PolicyOp.Size.AtWord.fits hit frame.stack.fits fun j outside =>
    frame.fixed j (by simp [volatile]; omega) (by omega) (by simp [HashOp.slots]; omega)
  obtain ⟨current, stack, entered⟩ := handler.segmentFrame code.layout ready args (by omega)
    fits link (a := m) (fun _ _ => rfl) hit
  exact ⟨⟨args, sp, buffer, dest, lower⟩,
    handler.segmentDecode code args count current stack entered⟩

theorem HashSlots.resume {ok : Bool}
    (slots : HashSlots e v u slot) (abi : BaseArgs e.v v e.start b)
    (frame : HashOp.Active e.domain v u (e.start+356) m)
    (answer : PolicyOp.Answer e.text e.domain s u pc a ok)
    (saved : SegmentSaved e u a m) :
    ∃ n w, HashOp.Active e.domain v w (e.start+356) a ∧ w 10 = ok.toNat ∧
      Link.AtPC e.text e.domain s n pc w a := by
  obtain ⟨n, w, held, status, hit⟩ := answer
  have := slots.sp
  have := slots.buffer
  have := slots.dest
  have := slots.endCount
  have := abi.sp
  exact ⟨n, w, frame.keep held (fun j lo hi => saved j (by omega)), status, hit⟩

theorem HashSlots.width {n : Nat}
    (slots : HashSlots e v u slot) (abi : BaseArgs e.v v e.start b)
    (saved : SegmentSaved e u a m)
    (width : readLE m 1 (HashOp.base v+1192) = n) :
    readLE a 1 (HashOp.base v+1192) = n := by
  have := slots.sp
  have := slots.buffer
  have := slots.dest
  have := slots.endCount
  have := abi.sp
  have := slots.hi
  exact (read_same _ _ (fun j lo hi => saved j (by omega))).trans width

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
