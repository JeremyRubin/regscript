import WalkExecAllHashSegments

/-! CHAIN reads its selector count before entering the shared segment
  loop. Only the reader cursor changes at that step. Keep the original
  frame as the reference for the saved state span and immediate bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v w u : Registers} {s : Cpu} {m a : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {tags rest : Bytes} {b count : UInt8}

private theorem SegmentReturn.saved {out : Option (List Bytes × State)}
    (result : SegmentReturn e s w pc lengths storage k pos rest a calls cursor out)
    (same : SegmentSaved e w a m) :
    SegmentReturn e s w pc lengths storage k pos rest m calls cursor out := by
  cases out with
  | none =>
    obtain ⟨r, answer, kept, caller⟩ := result
    exact ⟨r, answer, fun i live => (kept i live).trans (same i live), caller⟩
  | some pair =>
    obtain ⟨parts, next⟩ := pair
    obtain ⟨r, budget, current, answer, size⟩ := result
    exact ⟨r, budget, ⟨current.ready, fun i live => (current.saved i live).trans (same i live),
      current.bound, current.table⟩, answer, size⟩

theorem BaseHandler.chainSegments
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos (count::(tags++rest)) st m work calls cursor)
    (frame : HashOp.Active e.domain v u (e.start+248) m)
    (link : u 1 = address pc) (machine : u 10 = v 10) (readerEq : u 11 = v 11)
    (buffer : u 12 = HashOp.base v+184) (dest : u 13 = HashOp.base v+136)
    (size : count.toNat = tags.length)
    (hit : Link.AtPC e.text e.domain s fuel sites.segments u m) :
    ∃ w, Preserved u w ∧ HashSlots e v w 136 ∧ HashOp.Active e.domain v w (e.start+248) m ∧
      SegmentReturn e s w pc lengths storage k (pos+1+tags.length) rest m calls cursor
        (SegmentOp.decode k.ids.head? tags st) := by
  have rd := readerEq.trans abi.reader
  have fits := PolicyOp.Size.AtWord.fits hit frame.stack.fits fun j outside =>
    frame.fixed j (by simp [volatile]; omega) (by omega) (by simp [HashOp.slots]; omega)
  obtain ⟨header, wire, input⟩ := ready.segmentRead handler.ctrl.entry rd
  obtain ⟨w, held, _, back, state, reader', parts, out, n, entered⟩ :=
    code.count.enter fits handler.move.image hit header wire input
  have advanced := ready.segmentAdvance handler rd
  let a := OperandReader.advance (u 11) (pos+(count::(tags++rest)).length) (count::(tags++rest)) 1 m
  have := abi.sp
  have active : HashOp.Active e.domain v w (e.start+248) a :=
    frame.keep held (fun i lo hi => store_outside _ _ _ _ _ (by omega))
  obtain ⟨slots, result⟩ := handler.hashSegments code abi advanced active
    (back.trans link) (state.trans machine) (reader'.trans readerEq) (parts.trans buffer)
    (out.trans dest) (by decide) (n.trans size) entered
  exact ⟨w, held, slots, frame.keep held (fun _ _ _ => rfl),
    result.saved (fun i live => store_outside _ _ _ _ _ (by omega))⟩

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
    (frame : HashOp.Active e.domain v w (e.start+248) m)
    (answer : PolicyOp.Answer e.text e.domain s w pc a ok)
    (saved : SegmentSaved e w a m) :
    ∃ n t, HashOp.Active e.domain v t (e.start+248) a ∧ t 10 = ok.toNat ∧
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
