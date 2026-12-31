import WalkExecAllTapBank

/-! Read the requested depth with the linked numeric selector helper. Preserve the adjacent bank byte, including on conversion failure. -/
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

theorem BaseHandler.tapDepth
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (route : Tap.Route (loadLinked e.text 0) ext start)
    (code : Tap.Code (loadLinked e.text 0) start sites.byte sites.operand word sha writer)
    (resolve : ExtensionOp.Word.Code (loadLinked e.text 0) word sites.byte sites.source)
    (back : address (word+17) < 2^64)
    (ready : WriteState e lengths storage k pos (sel::rest) st m work calls cursor)
    (caller : TapCaller e w t v b m)
    (live : TapLive e v q (ext+393) m)
    (source : TapSource e v m p xs)
    (bank : readLE m 1 (Tap.base v+151) = id.toNat)
    (hit : Link.AtPC e.text e.domain s fuel (start+31) q m) :
    TapRead e s w t ext start lengths storage k (pos+1) rest b st work calls cursor id
      (do let n ← Replay.number st k.ids.head? sel; return (xs,n)) := by
  have entry := handler.ctrl.entry
  have image := handler.move.image
  have := caller.caller.inner.top.trans caller.caller.args.sp
  have := caller.frame.stack.top
  have := caller.frame.sp
  have := live.stack.top
  have := live.stack.fits 2
  have := caller.reader
  have := caller.machine
  have := handler.space.wire
  have endPC := ready.state.driver.bounds.2
  change e.activation.origin e.dir + (pos + (sel::rest).length) ≤ e.program.length at endPC
  let y := put (Tap.depthRegs rv q) 1 (address (start+36))
  have active : TapLive e v y (ext+393) m :=
    (((live.temp 12 _ (.inl rfl)).temp 10 _ (.inl rfl)).temp 11 _ (.inl rfl)).temp 1 _ (.inr rfl)
  have first := hit.then_tail image (by decide) (code.depth rv q)
  have call : Link.AtPC e.text e.domain s (fuel+3+2) word y m :=
    first.then_tail image (by decide) (RV64.Replay.direct_call code.depthCall _)
  have mac : y 10 = v 10 := by
    change rv.plus (q 9) 0 = _
    rw [live.state]; exact Nat.mod_eq_of_lt (live.stack.fits 10)
  have rd : y 11 = v 11 := by
    change rv.plus (q 18) 0 = _
    rw [live.reader]; exact Nat.mod_eq_of_lt (live.stack.fits 11)
  have dest : y 12 = Tap.base v+136 := by
    change rv.plus (q 2) 136 = _
    rw [live.sp]; exact live.stack.space.addr (by decide)
  obtain ⟨header, wire, input⟩ := ready.segmentRead entry caller.reader
  have words := handler.extensionWords (lo := Tap.base v-48) (hi := Tap.base v+144)
    resolve back ready caller.machine caller.reader (by omega) (by omega)
  have := active.sp
  have := live.stack.space.below
  obtain ⟨_, r, z, kept, ok, done, restData, value, same, _⟩ :=
    words.run image call ⟨by rw [caller.machine, entry.machine]; exact entry.room,
      header, wire, by omega, by omega⟩ .refl input (pc := start+36) rfl mac rd
      (by omega) (by omega) (by omega)
      (fun i lo hi => handler.segmentMapped i (by unfold Word.base at lo; omega)
        (by unfold Word.base at hi; omega))
      (fun i lo hi => handler.segmentMapped i (by omega) (by omega))
  have saved := caller.keep (a := z) (fun i lo => same i (by omega) (by omega))
    (fun i lo hi => same i (by omega) (by omega))
  have next := active.keep kept (a := z) (fun i lo hi => same i (by omega) (by omega))
  have retained := source.keep caller live.stack (z := z) (fun i lo hi => same i (by omega) hi)
  have position := restData.pos
  rw [caller.reader, List.length_cons, show pos+(rest.length+1)-rest.length = pos+1 by omega]
    at position
  have current := ready.extensionAdvance (args := [sel]) (rest := rest) handler (a := z)
    (fun i area cursor => same i (by omega) (by omega)) position
  have test := code.depthCheck r
  change r 10 = (Replay.number st k.ids.head? sel).isSome.toNat at ok
  cases result : Replay.number st k.ids.head? sel with
  | none =>
    rw [result] at ok
    rw [if_pos (show r 10 = 0 from ok)] at test
    exact saved.reject handler layout route code next.toFrame ok
      (done.then_tail image (by decide) test) current.kept
  | some depth =>
    rw [result] at ok
    rw [if_neg (show r 10 ≠ 0 by rw [ok]; exact (by decide : (1 : Nat) ≠ 0))] at test
    have n := value depth result
    rw [dest] at n
    have idRead : readLE z 1 (Tap.base v+151) = id.toNat :=
      (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans bank
    exact ⟨_, _, _, _, _, saved, current,
      ⟨next.toFrame, next.state, next.dst, retained.node, idRead, n⟩,
      retained.valid, retained.writer, retained.safe, done.then_tail image (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
