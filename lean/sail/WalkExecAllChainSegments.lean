import WalkExecAllHashSegments

/-! CHAIN consumes a count byte in the segment reader. Normalizing
  the caller's volatile a4 lets the remainder use the shared decoder. -/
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
    (ready : WriteState e lengths storage k pos (count::(tags++rest)) st m work calls cursor)
    (frame : HashOp.Active e.domain v u (e.start+265) m)
    (link : u 1 = address pc) (machine : u 10 = v 10) (readerEq : u 11 = v 11)
    (buffer : u 12 = HashOp.base v+184) (dest : u 13 = HashOp.base v+136)
    (size : count.toNat = tags.length)
    (hit : Link.AtPC e.text e.domain s fuel sites.segments u m) :
    ∃ w, Preserved u w ∧ HashSlots e v w 136 ∧ HashOp.Active e.domain v w (e.start+265) m ∧
      SegmentReturn e s w pc lengths storage k (pos+1+tags.length) rest m calls cursor
        (SegmentOp.decode k.ids.head? tags st) := by
  let w := put u 14 count.toNat
  have held : Preserved u w := .put_reg _ _ _ rfl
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
  have norm : SegmentArgs e w := ⟨args.machine, args.reader, args.above, args.stack,
    args.floor, args.hi, args.destLo, args.destHi, args.apart⟩
  refine ⟨w, held, ⟨norm, sp, buffer, dest, by decide⟩, frame.keep held (fun _ _ _ => rfl), ?_⟩
  obtain ⟨current, active, step⟩ := handler.segmentFrame code.countedPush ready args
    (by omega) fits link rfl hit
  obtain ⟨header, wire, input⟩ := current.ready.segmentRead handler.ctrl.entry rd
  obtain ⟨r, read, next⟩ := code.count.read handler.move.image step active
    (by omega) header wire input
  let a := OperandReader.advance (u 11) (pos+(count::(tags++rest)).length)
    (count::(tags++rest)) 1 (SegmentOp.saved .plain u m)
  have state : SegmentState e w lengths storage k (pos+1) (tags++rest) st
      a m work calls cursor [] := by
    refine ⟨current.ready.segmentAdvance handler rd, ?_, by decide, SegmentOp.Descriptors.nil⟩
    intro j region
    have rgn : u 2 ≤ j ∧ j < e.v 2 ∧ (j < u 12 ∨ u 12+1024 ≤ j) ∧
        (j < u 13 ∨ u 13+8 ≤ j) ∨ e.v 2+22472 ≤ j ∧ j < e.v 2+22576 ∨
        (j < e.v 2-execStackDepth ∨ e.v 2+10590 ≤ j) ∧
        (j < e.v 10+16 ∨ e.v 10+24 ≤ j) := region
    exact (store_outside _ _ _ _ _ (by omega)).trans (current.saved j rgn)
  have := handler.ctrl.entry.high
  have := handler.ctrl.entry.top
  have := handler.ctrl.entry.machine
  have := args.machine
  have := args.destHi
  obtain ⟨_, loop, _⟩ := code.loops
  exact handler.segmentDecode loop norm size state
    (code.count.enter loop.charge loop.layout handler.move.image next read
      (state.machine handler norm) args.destLo (by change u 13+8 ≤ u 10; omega))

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
    (slots : HashSlots e v w 136) (abi : BaseArgs e.v v e.start b)
    (frame : HashOp.Active e.domain v w (e.start+265) m)
    (answer : PolicyOp.Answer e.text e.domain s w pc a ok)
    (saved : SegmentSaved e w a m) :
    ∃ n t, HashOp.Active e.domain v t (e.start+265) a ∧ t 10 = ok.toNat ∧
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
