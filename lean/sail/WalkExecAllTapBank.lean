import WalkExecAllTapInput
import WalkExecAllExtensionByte

/-! Reading the bank byte and numeric depth changes the cursor and the scratch area below the saved node. -/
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

theorem TapSource.keep (h : TapSource e v m p xs)
    (caller : TapCaller e w t v b m) (stack : Tap.Stack e.domain v pc)
    (same : ∀ i, (i < e.v 2-writerDepth ∨ Tap.base v+152 ≤ i) →
      (i < v 11+16 ∨ v 11+24 ≤ i) → z i = m i) : TapSource e v z p xs := by
  have := caller.caller.inner.top.trans caller.caller.args.sp
  have := caller.frame.stack.top
  have := caller.frame.sp
  have := stack.top
  have := caller.reader
  have := h.valid.1
  exact ⟨⟨⟨h.node.size, h.node.source.keep (fun i lo hi => same i (by omega) (by omega)),
    h.node.separate⟩, (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans h.node.ptr,
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans h.node.width⟩,
    h.valid, h.writer, h.safe⟩

theorem BaseHandler.tapBank
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Tap.Code (loadLinked e.text 0) start sites.byte sites.operand word sha writer)
    (ready : WriteState e lengths storage k pos (id::rest) st m work calls cursor)
    (caller : TapCaller e w t v b m)
    (live : TapLive e v q pc m)
    (source : TapSource e v m p xs)
    (hit : Link.AtPC e.text e.domain s fuel (start+26) q m) :
    ∃ r z n, TapCaller e w t v b z ∧ WriteState e lengths storage k (pos+1) rest st z work calls cursor ∧
      TapLive e v r pc z ∧ TapSource e v z p xs ∧ readLE z 1 (Tap.base v+151) = id.toNat ∧
      Link.AtPC e.text e.domain s n (start+31) r z := by
  have entry := handler.ctrl.entry
  have image := handler.move.image
  have := caller.caller.inner.top.trans caller.caller.args.sp
  have := caller.frame.stack.top
  have := caller.frame.sp
  have := live.stack.top
  have := live.stack.fits 2
  have := caller.reader
  have := handler.space.wire
  have endPC := ready.state.driver.bounds.2
  change e.activation.origin e.dir + (pos + (id::rest).length) ≤ e.program.length at endPC
  let y := put (Tap.bankRegs rv q) 1 (address (start+30))
  have active : TapLive e v y pc m :=
    ((live.temp 11 _ (.inl rfl)).temp 10 _ (.inl rfl)).temp 1 _ (.inr rfl)
  have first := hit.then_tail image (by decide) (code.bank rv q)
  have call : Link.AtPC e.text e.domain s (fuel+2+2) sites.byte y m :=
    first.then_tail image (by decide) (RV64.Replay.direct_call code.bankCall _)
  have rd : y 10 = v 11 := by
    change rv.plus (q 18) 0 = _
    rw [live.reader]; exact Nat.mod_eq_of_lt (live.stack.fits 11)
  have dest : y 11 = Tap.base v+151 := by
    change rv.plus (q 2) 151 = _
    rw [live.sp]; exact live.stack.space.addr (by decide)
  obtain ⟨header, wire, input⟩ := ready.segmentRead entry caller.reader
  obtain ⟨r, kept, ok, back, _, slot⟩ := operand_byte handler.links.leaf call
    (pc := start+30) rfl rd dest header wire input (by omega) (by omega) (by omega)
  let z := storeLE (OperandReader.advance (v 11) (pos+(id::rest).length) (id::rest) 1 m)
    1 (Tap.base v+151) id.toNat
  have same (i : Nat) (away : i < e.v 2-writerDepth ∨ Tap.base v+152 ≤ i)
      (cursor : i < v 11+16 ∨ v 11+24 ≤ i) : z i = m i := by
    unfold z OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]
  have current := (ready.segmentAdvance handler caller.reader).scratch entry handler.space
    handler.arena handler.origin (z := z) (fun i away => store_outside _ _ _ _ _ (by omega))
  have test := code.bankCheck r
  rw [if_neg (by omega)] at test
  exact ⟨_, z, _, caller.keep (fun i lo => same i (by omega) (by omega))
    (fun i lo hi => same i (by omega) (by omega)), current,
    active.keep kept (fun i lo hi => same i (by omega) (by omega)),
    source.keep caller live.stack same, slot, back.then_tail image (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
