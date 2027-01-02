import WalkExecAllHashSegments
import WalkExecAllSegmentList

/-! CHAIN supplies the decoded count to rs_segment_list in a4. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v w u : Registers} {s : Cpu} {m a : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {tags rest : Bytes} {b count : UInt8}

theorem BaseHandler.chainSegments
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos (tags++rest) st m work calls cursor)
    (frame : HashOp.Active e.domain v u (e.start+273) m)
    (link : u 1 = address pc) (machine : u 10 = v 10) (readerEq : u 11 = v 11)
    (buffer : u 12 = HashOp.base v+200) (dest : u 13 = HashOp.base v+144)
    (size : u 14 = tags.length)
    (hit : Link.AtPC e.text e.domain s fuel start u m) :
    ∃ w, Preserved u w ∧ HashSlots e v w 144 ∧ HashOp.Active e.domain v w (e.start+273) m ∧
      SegmentReturn e s w pc lengths storage k (pos+tags.length) rest m calls cursor
        (SegmentOp.decode k.ids.head? tags st) := by
  have rd := readerEq.trans abi.reader
  have fits := PolicyOp.Size.AtWord.fits hit frame.stack.fits fun j outside =>
    frame.fixed j (by simp [volatile]; omega) (by omega) (by simp [HashOp.slots]; omega)
  have := handler.space.room
  have := frame.stack.top
  have := abi.sp
  have sp := frame.sp
  have args : SegmentArgs e u := by
    refine ⟨machine.trans abi.machine, rd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try unfold SegmentOp.bottom
    all_goals omega
  exact ⟨u, fun _ _ => rfl, ⟨args, sp, buffer, dest, by decide⟩, frame,
    handler.segmentList code args (by omega) fits link size ready hit⟩

theorem HashSlots.beforeCount {slot offset size value : Nat}
    (slots : HashSlots e v w slot) (saved : SegmentSaved e w a m)
    (inside : offset+size ≤ slot) (field : readLE m size (HashOp.base v+offset) = value) :
    readLE a size (HashOp.base v+offset) = value := by
  have := slots.sp
  have := slots.buffer
  have := slots.dest
  have := slots.endCount
  have := slots.destHi
  exact (read_same _ _ (fun i lo hi => saved i (by omega))).trans field

/-- The decoded starting index survives in s3 across the segment call. -/
theorem HashSlots.resumeChain {ok : Bool}
    (slots : HashSlots e v w 144) (abi : BaseArgs e.v v e.start b)
    (frame : HashOp.Active e.domain v w (e.start+273) m)
    (answer : PolicyOp.Answer e.text e.domain s w pc a ok)
    (saved : SegmentSaved e w a m) :
    ∃ n t, HashOp.Active e.domain v t (e.start+273) a ∧ t 10 = ok.toNat ∧
      t 19 = w 19 ∧ Link.AtPC e.text e.domain s n pc t a := by
  obtain ⟨n, t, held, status, hit⟩ := answer
  have := slots.sp
  have := slots.buffer
  have := slots.dest
  have := abi.sp
  exact ⟨n, t, frame.keep held (fun i lo hi => saved i (by omega)), status, held 19 rfl, hit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
