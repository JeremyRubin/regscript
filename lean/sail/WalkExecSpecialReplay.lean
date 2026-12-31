import WalkExecOrdinaryReplay

/-! Split bank, direct call and batch events at their physical suffixes.
  The call effects own argument loading, invocation and restoration.
  Dispatch and the next byte offset belong to the enclosing walker. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {dir : ReleaseControl.Directory} {definition : Option Nat}
  {d : ReleaseControl.Depth} {b : UInt8} {tail rest : Bytes}
  {fuel pos ifs loops : Nat} {ids : List Nat} {atom : ReleaseControl.Atom}

/-- Any successfully framed instruction other than a success marker
    reaches a handler and partitions its input into physical spans. -/
theorem frameFacts {f : ReleaseControl.Frame}
    (read : Extensions.reader dir definition loops b tail = some f)
    (live : f ≠ .ordinary .success) :
    Pending b ∧ (f.physical tail).partitions tail := by
  refine ⟨?_, Extensions.reader_parts _ _ _ _ _ _ read⟩
  intro marked
  exact live (Option.some.inj (read.symm.trans (activeMarker dir definition loops tail marked)))

theorem specialSuffix
    (read : Extensions.reader dir definition loops b tail = some (.special atom rest))
    (room : (b::tail).length ≤ fuel+1) :
    tail = tail.take (tail.length-rest.length) ++ rest ∧ rest.length ≤ fuel := by
  have split : tail = tail.take (tail.length-rest.length) ++ rest :=
    Extensions.reader_parts _ _ _ _ _ _ read
  have size := congrArg List.length split
  rw [List.length_append] at size
  rw [List.length_cons] at room
  exact ⟨split, by omega⟩

theorem specialRange {σ : Type} {e : ReleaseControl.Effects σ}
    {call : ReleaseControl.Invoke σ} {st : σ}
    (read : Extensions.reader dir definition d.loops b tail = some (.special atom rest)) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader =
      (ReleaseControl.execInstr e call ids ifs st (.atom pos atom)).bind
        (fun state => ReleaseReplay.range dir definition e call fuel (pos+1+tail.length-rest.length) d rest ids ifs state Extensions.reader) := by
  rw [ReleaseReplay.range, read, ReleaseControl.execInstr]
  simp only [ReleaseReplay.enter, bind, pure, Option.bind_assoc, Option.bind_some]

variable {st next : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

theorem UnitDispatch.specialRange (dispatch : UnitDispatch e)
    (read : Extensions.reader dir definition d.loops b tail = some (.special atom rest)) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader =
      if st.remaining = 0 then none else
        (ReleaseControl.runAtom e call ids ifs pos (dispatchState st) atom).bind
          (fun state => ReleaseReplay.range dir definition e call fuel (pos+1+tail.length-rest.length) d rest ids ifs state Extensions.reader) := by
  have event : ReleaseControl.execInstr e call ids ifs st (.atom pos atom) =
      ((e.debit 1 st).map e.dispatch).bind (fun u => ReleaseControl.runAtom e call ids ifs pos u atom) := by
    rw [ReleaseControl.execInstr, Option.map_eq_bind, Option.bind_assoc]
    rfl
  rw [Preflight.specialRange read, event, dispatch]
  split <;> rfl

theorem UnitDispatch.specialNext (dispatch : UnitDispatch e)
    (read : Extensions.reader dir definition d.loops b tail = some (.special atom rest))
    (paid : st.remaining ≠ 0)
    (ran : ReleaseControl.runAtom e call ids ifs pos (dispatchState st) atom = some next) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader =
      ReleaseReplay.range dir definition e call fuel (pos+1+tail.length-rest.length) d rest ids ifs next Extensions.reader := by
  rw [dispatch.specialRange read, if_neg paid, ran, Option.bind_some]

theorem UnitDispatch.specialReject (dispatch : UnitDispatch e)
    (read : Extensions.reader dir definition d.loops b tail = some (.special atom rest))
    (stop : st.remaining = 0 ∨ ReleaseControl.runAtom e call ids ifs pos (dispatchState st) atom = none) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader = none := by
  rw [dispatch.specialRange read]
  rcases stop with short | rejected
  · rw [if_pos short]
  rw [rejected, Option.bind_none, ite_self]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
