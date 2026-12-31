import ExecSegmentCode
import WalkExecAllSegmentAppend
import WalkExecAllSegmentCursor
import ExecSegmentSelect
import ExecSegmentCountRead

/-! Run the selector loop for an arbitrary nonempty operand list.
  The loop index counts wire bytes, independently of the number of
  live spans. A failed append returns before fetching another byte. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge SegmentOp

variable {route : SegmentOp.Route} {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}

private theorem SegmentState.save (route : SegmentOp.Route)
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor parts)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (args : SegmentArgs e v) (r : Registers) :
    SegmentState e v lengths storage k pos rest st (nestedSave route v r m)
      a work calls cursor parts := by
  have := args.above
  have := args.hi
  have := args.stack
  have := args.floor
  have := route.form.bounds
  have top : route.form.base v+route.form.width = v 2 := by unfold Form.base; omega
  have same (j : Nat) (away : j < bottom v ∨ route.form.base v ≤ j) :
      nestedSave route v r m j = m j := nestedSave.keep args.floor away
  refine ⟨current.ready.scratch handler.ctrl.entry handler.space handler.arena handler.origin
    (fun j away => same j (by omega)), ?_, current.bound, ?_⟩
  · exact fun j region => (same j (by omega)).trans (current.saved j region)
  exact current.table.keep (fun j lo hi => same j (by omega))
    (fun _ _ valid => valid.keep (fun j outside _ => same j (by omega)))

private theorem SegmentState.advance
    (current : SegmentState e v lengths storage k pos (sel::rest) st m a work calls cursor parts)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (args : SegmentArgs e v) :
    SegmentState e v lengths storage k (pos+1) rest st
      (OperandReader.advance (v 11) (pos+(sel::rest).length) (sel::rest) 1 m)
      a work calls cursor parts := by
  have := args.hi
  have := args.reader
  have := current.bound
  have same (j : Nat) (away : j < e.v 2+10104 ∨ e.v 2+10112 ≤ j) :
      OperandReader.advance (v 11) (pos+(sel::rest).length) (sel::rest) 1 m j = m j :=
    store_outside _ _ _ _ j (by omega)
  exact ⟨current.ready.segmentAdvance handler args.reader,
    fun j r => (same j (by omega)).trans (current.saved j r), current.bound,
    current.table.keep (fun j lo hi => same j (by omega))
      (fun _ _ valid => valid.keep (fun j outside _ => same j (by omega)))⟩

private theorem SegmentResult.banks {banks : List ReleaseMachine.Bank}
    {out : Option (List Bytes × List ReleaseMachine.Bank)}
    (run : SegmentResult route e s v pc start i lengths storage k pos rest
      {st with banks} a work calls cursor out) :
    SegmentResult route e s v pc start i lengths storage k pos rest st a work calls cursor out := by
  cases out <;> exact run

theorem BaseHandler.segmentLoop {appendPC : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : LoopCode (loadLinked e.text 0) start appendPC sites.source route)
    (args : SegmentArgs e v) (bound : v 14 ≤ 64) (size : i+tags.length = v 14)
    (more : tags ≠ [])
    (current : SegmentState e v lengths storage k pos (tags++rest) st m a work calls cursor parts)
    (live : SegmentOp.Live route e.domain v w pc m i parts.length)
    (hit : Link.AtPC e.text e.domain s fuel (start+25) w m) :
    SegmentResult route e s v pc (start+41) (v 14) lengths storage k (pos+tags.length)
      rest st a work calls cursor (collect st.registers k.ids.head? tags parts st.banks) := by
  have image := handler.move.image
  induction tags generalizing i pos parts st m w fuel with
  | nil => contradiction
  | cons sel tags ih =>
    rw [List.length_cons] at size
    rw [List.cons_append] at current
    obtain ⟨header, wire, input⟩ := current.ready.segmentRead handler.ctrl.entry args.reader
    have above : v 2 ≤ v 11 := by
      have := args.above
      have := args.hi
      rw [args.reader]
      omega
    obtain ⟨t, next, tag, fetched⟩ := code.select.fetch image hit live above header wire input
    obtain ⟨r, called, link, machine, selEq, buf, ptr, invoke⟩ :=
      code.select.invoke image fetched next tag
    obtain ⟨_, entered, statePtr, byte, buffer, cursorPtr, branch⟩ :=
      code.app.enter image invoke called link machine selEq buf ptr
    have step := handler.segmentAppend code.layout code.app code.select code.plural code.single args
      ((current.advance handler args).save route handler args r) entered statePtr buffer cursorPtr byte branch
    rw [collect]
    cases result : SegmentOp.append st.registers k.ids.head? st.banks parts sel with
    | none =>
      rw [result] at step
      exact step
    | some pair =>
      obtain ⟨xs, banks⟩ := pair
      rw [result] at step
      obtain ⟨a', r, _, state, saved, back⟩ := step
      obtain ⟨u, after, test⟩ := code.select.advance image back saved bound (by omega)
      rw [List.length_cons, show pos+(tags.length+1) = pos+1+tags.length by omega]
      by_cases done : tags = []
      · subst tags
        have last : i+1 = v 14 := by simp only [List.length_nil] at size; omega
        rw [if_pos last] at test
        rw [last] at after
        exact ⟨a', u, _, state, after, test⟩
      have := List.length_pos_iff.mpr done
      rw [if_neg (show i+1 ≠ v 14 by omega)] at test
      exact SegmentResult.banks (st := st) (banks := banks)
        (ih (by omega) done state after test)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
