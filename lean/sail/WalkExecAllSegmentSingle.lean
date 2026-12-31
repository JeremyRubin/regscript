import WalkExecAllSegmentState
import ExecSegmentSingle
import ExecSegmentDescriptors

/-! An ordinary selector resolves one source into the next descriptor.
  A full table rejects before the source call. A missing source returns
  without writing either word of the descriptor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open Verifier CSource.Charge

variable {e : Main} {scope : Scope} {st : State} {m : RAM} {s : Cpu} {v w : Registers}
  {lengths storage slots policy take reader writer cell start pos cursor fuel pc i n : Nat}
  {site : BatchId.Site} {sites : BaseSites} {sel : UInt8} {rest : Bytes}
  {work : Work} {calls : UInt32}

theorem BaseHandler.segmentSingle {route : SegmentOp.Route} {loop : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (sing : SegmentOp.SingleCode (loadLinked e.text 0) start sites.source)
    (app : SegmentOp.AppendCode (loadLinked e.text 0) start)
    (select : SegmentOp.SelectCode (loadLinked e.text 0) loop start route)
    (layout : SegmentOp.Layout (loadLinked e.text 0) loop route.form)
    (ready : WriteState e lengths storage scope pos rest st m work calls cursor)
    (hit : Link.AtPC e.text e.domain s fuel (start+62) w m)
    (live : SegmentOp.Nested route e.domain v w pc (loop+38) m i n)
    (tag : w 11 = sel.toNat) (small : n ≤ 64) (machine : v 10 = e.v 10)
    (statePtr : w 10 = v 10) (parts : w 12 = v 12) (ptr : w 13 = route.form.base v+route.form.delta)
    (floor : e.v 2-writerDepth ≤ SegmentOp.bottom v)
    (above : v 2 ≤ v 12) (scratch : e.v 2-writerDepth ≤ v 12 ∧ v 12+1024 ≤ e.v 2) :
    if n < 64 then
      match SourceOp.value st.registers st.banks scope.ids.head? sel with
      | none => PolicyOp.Answer e.text e.domain s v pc m false
      | some xs => ∃ fuel t a, SegmentOp.Live route e.domain v t pc a i (n+1) ∧
          (∀ j, j < v 12+16*n ∨ v 12+16*(n+1) ≤ j →
            (j < SegmentOp.bottom v ∨ v 2 ≤ j) → a j = m j) ∧
          SegmentOp.Descriptors e.domain a (v 12+16*n) [xs] (SegmentValid e) ∧
          Link.AtPC e.text e.domain s fuel (loop+39) t a
    else PolicyOp.Answer e.text e.domain s v pc m false := by
  have entry := handler.ctrl.entry
  have image := handler.move.image
  have := entry.machine
  have := entry.room
  have := entry.top
  have := entry.high
  have := live.stack.top route.form
  have := route.form.bounds
  unfold SegmentOp.bottom at floor
  have startCall := sing.enter app select layout image hit live tag statePtr parts ptr
    small (by omega) (by omega)
  by_cases room : n < 64
  · rw [if_pos room] at startCall ⊢
    obtain ⟨t, _, call, source⟩ := startCall
    have target := call.machine.trans machine
    have dest := call.dest
    have inside : e.v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ e.v 2 := by omega
    have ordinal := ready.frames.ordinal ready.idle
    have state := ready.state
    rw [handler.origin] at state
    have := handler.space.rom
    have data := state.operandInputs entry handler.move.constants (by omega)
      (a := m) (fun _ _ _ => rfl) target inside
    have same := RangeWrites.refl e.v m
    cases value : SourceOp.value st.registers st.banks scope.ids.head? sel with
    | none =>
      have missing := handler.ctrl.reads ready.cells same target inside handler.move.select
        handler.access image source call.abi data
      rw [ordinal, value] at missing
      exact sing.resume (ok := false) app select layout image call missing (fun _ _ _ => rfl) room
    | some xs =>
      obtain ⟨p, back, borrow, clear, pointer⟩ := ready.cells.resolve entry handler.space
        handler.rom handler.arena handler.gap handler.endPtr same ordinal value same target
        inside handler.move.select handler.access image source call.abi data
      have result := sing.resume (ok := true) app select layout image call back
        (fun j _ hi => SourceOp.output.keep (.inl (by omega))) room
      rw [if_pos rfl] at result
      obtain ⟨k, u, current, next⟩ := result
      rw [target] at clear
      have valid := handler.segmentValid ready.cells pointer clear
      have bound := ready.cells.sourceBound handler.arena _ _ _ value
      refine ⟨k, u, _, current, fun j away other =>
        (SegmentOp.increment.outside live.stack.room other).trans (SourceOp.output.keep (by omega)), ?_, next⟩
      rw [← dest]
      apply (SegmentOp.Descriptors.singleton borrow bound valid).keep
      · exact fun _ lo _ => SegmentOp.increment.outside live.stack.room (by unfold SegmentOp.bottom; omega)
      intro q len ok
      exact ok.keep fun _ region _ => SegmentOp.increment.outside live.stack.room (by unfold SegmentOp.bottom; omega)
  rw [if_neg room] at startCall ⊢
  exact startCall

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
