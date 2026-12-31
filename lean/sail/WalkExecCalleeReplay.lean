import WalkExecReplay

/-! A parsed routine must have a first byte, including an alias.
  With no work after the last argument, the release invoke guard
  fails or the first instruction fails its dispatch debit. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open ReleaseControl

variable {program wire : Bytes} {dir : ReleaseControl.Directory} {cost first i : Nat}
  {defs : List Routine} {defn : Routine} {e : Effects ReleaseMachine.State}
  {st : ReleaseMachine.State}

/-- Even a zero-width declaration inherits a nonempty body. -/
theorem routine_nonempty (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (body : (dir.starts.2.zip dir.routines)[i]? = some (first,wire)) : 0 < wire.length := by
  rw [← ReleaseLocations.parse_eq] at parsed
  obtain ⟨⟨plan, charge⟩, ok, eq⟩ := Option.map_eq_some_iff.mp parsed
  cases eq
  have valid := ReleaseLocations.parse_valid ok
  obtain ⟨_, span⟩ := List.getElem?_zip_eq_some.mp body
  rw [ReleaseLocations.routine_lookup] at span
  obtain ⟨range, inside, raw⟩ := Option.map_eq_some_iff.mp span
  have member := List.mem_of_getElem? inside
  change (program.drop range.start).take range.size = wire at raw
  rw [← raw, valid.routine_length member]
  exact (valid.routine range member).1

private theorem codeDepleted {code : List Instr} {call : ReleaseControl.Invoke ReleaseMachine.State}
    (compiled : scan dir (some first) wire Extensions.reader = .code code) (nonempty : 0 < wire.length)
    (debit : e.debit 1 st = none) : execList e call [] 0 st code = none := by
  rw [ReleaseReplay.range_eq dir (some first) e call wire.length 0 ⟨0,0⟩ wire [] code compiled]
  cases wire with
  | nil => contradiction
  | cons h tail =>
    simp only [execList, List.reverse_nil, List.length_cons, Option.bind_some, ReleaseReplay.range]
    cases Extensions.reader dir (some first) 0 h tail <;>
      simp only [ReleaseReplay.enter, bind, Option.bind_some, debit, Option.bind_none]

theorem UnitDispatch.depleted (dispatch : UnitDispatch e)
    (found : defs[i]? = some defn)
    (compiled : routineUsing Extensions.reader dir (first,wire) = some defn)
    (nonempty : 0 < wire.length) (empty : st.remaining = 0) :
    invoke e defs [] 0 i st = none := by
  have paid := dispatch st
  rw [if_pos empty] at paid
  have debit : (e.callee i).debit 1 st = none := Option.map_eq_none_iff.mp paid
  unfold invoke
  cases defs.length with
  | zero => rfl
  | succ fuel =>
    unfold routineUsing at compiled
    cases read : scan dir (some first) wire Extensions.reader with
    | invalid | success => rw [read] at compiled; contradiction
    | code code =>
      rw [read] at compiled
      cases compiled
      rw [invokeFuel, found]
      simp only [bind, Option.bind_some, guard]
      split
      · exact codeDepleted read nonempty debit
      · rfl

theorem UnitDispatch.reject {b id : UInt8} {args : List ReleaseBatch.Arg}
    (dispatch : UnitDispatch e) (found : defs[id.toNat]? = some defn)
    (compiled : routineUsing Extensions.reader dir (first,wire) = some defn)
    (nonempty : 0 < wire.length)
    (exhausted : ∀ final, recordArgs (callEffects e (invoke e defs) [] 0) dir.cursorBanks b args st =
      some final → final.remaining = 0) :
    invokeRecord (callEffects e (invoke e defs) [] 0) dir.cursorBanks b id args st = none := by
  unfold invokeRecord
  cases read : recordArgs (callEffects e (invoke e defs) [] 0) dir.cursorBanks b args st with
  | none => rfl
  | some final => exact dispatch.depleted found compiled nonempty (exhausted _ read)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
