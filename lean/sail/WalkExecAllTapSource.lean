import WalkExecAllTapInput
import WalkExecAllPathBorrow

/-! Resolve the node through rs_source and preserve it across later operand reads and accounting. -/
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

def tapNode (st : State) (ord : Option Nat) (src : UInt8) : Option Bytes := do
  let xs ← SourceOp.value st.registers st.banks ord src
  if xs.length = 32 then some xs else none

theorem BaseHandler.tapSource
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (route : Tap.Route (loadLinked e.text 0) ext start)
    (code : Tap.Code (loadLinked e.text 0) start sites.byte sites.operand word sha writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : TapCaller e w t v b m)
    (live : TapLive e v q (ext+408) m)
    (target : q 10 = e.v 10) (sel : q 11 = src.toNat) (dest : q 12 = Tap.base v+152)
    (link : q 1 = address (start+20))
    (hit : Link.AtPC e.text e.domain s fuel sites.source q m) :
    TapNodeRead e s w t v ext start lengths storage k pos rest b st work calls cursor
      (tapNode st k.ids.head? src) := by
  have entry := handler.ctrl.entry
  have image := handler.move.image
  have sp := caller.caller.inner.top.trans caller.caller.args.sp
  have := caller.frame.sp
  have := caller.frame.stack.top
  have := live.stack.top
  have := live.stack.fits 2
  have inside : e.v 2-writerDepth ≤ q 12 ∧ q 12+16 ≤ e.v 2 := by omega
  have state := ready.state
  rw [handler.origin] at state
  have := handler.space.rom
  have data := state.operandInputs entry handler.move.constants (by omega)
    (a := m) (fun _ _ _ => rfl) target inside
  have ret : address (start+20) < 2^64 := by
    rw [← link]
    exact PolicyOp.Size.AtWord.fits hit live.stack.fits (fun i outside =>
      live.fixed i (by simp [volatile]; omega) (by omega) (by simp [Tap.slots]; omega)) 1
  have abi : SourceOp.Args q (start+20) src :=
    ⟨link, ret, sel, by rw [target, entry.machine]; exact entry.room, by omega⟩
  have same := RangeWrites.refl e.v m
  have ordinal := ready.frames.ordinal ready.idle
  unfold tapNode
  cases value : SourceOp.value st.registers st.banks k.ids.head? src with
  | none =>
    have missing := handler.ctrl.reads ready.cells same target inside handler.move.select
      handler.access image hit abi data
    rw [ordinal, value] at missing
    obtain ⟨_, r, held, zero, done⟩ := missing
    have step := code.read rv r
    dsimp only at step
    rw [zero, if_pos (by rfl)] at step
    have failed := live.keep held (fun _ _ _ => rfl)
    exact caller.reject handler layout route code
      ((failed.temp 11 _ (.inl rfl)).temp 10 _ (.inl rfl)).toFrame rfl
      (done.then_tail image (by decide) step) ready.kept
  | some xs =>
    obtain ⟨p, ⟨n, r, held, one, done⟩, borrow, clear, pointer⟩ := ready.cells.resolve entry
      handler.space handler.rom handler.arena handler.gap handler.endPtr same ordinal value same
      target inside handler.move.select handler.access image hit abi data
    rw [target] at clear
    have valid := handler.segmentValid ready.cells pointer clear
    have := borrow.room
    obtain ⟨address, size⟩ := SourceOp.output.fields (v := q) (m := m)
      (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [dest] at address size
    let z := SourceOp.output q p xs.length m
    have current := ready.scratch (z := z) entry handler.space handler.arena handler.origin
      (fun i away => SourceOp.output.keep (by omega))
    have saved := caller.keep (a := z) (fun i lo => SourceOp.output.keep (by omega))
      (fun i lo hi => SourceOp.output.keep (by omega))
    have resume := live.keep (a := z) held (fun i lo hi => SourceOp.output.keep (by omega))
    obtain ⟨u, _, next, zero, exit⟩ := resume.checked code image done one size
    simp only [bind, Option.bind]
    by_cases width : xs.length = 32
    · rw [if_pos width] at exit ⊢
      have := valid.1
      have counters := pointer.countersClear ready.cells handler
      exact ⟨_, _, _, _, saved, current, next, ⟨⟨⟨width, borrow, by omega⟩, address,
        size.trans width⟩, valid, fun _ => pointer.writerSource ready.cells handler.rom, by omega⟩, exit⟩
    rw [if_neg width] at exit ⊢
    exact saved.reject handler layout route code next.toFrame zero exit current.kept

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
