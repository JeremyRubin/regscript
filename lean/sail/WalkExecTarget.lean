import WalkExecArgInputs

/-! Select the compiled routine and its input span using the same
  ID as the arity lookup. Preflight supplies the successful scan. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge ReleaseControl

private theorem compiledAt {dir : ReleaseControl.Directory} {rows : List (Nat × Bytes)} {defs : List Routine}
    {i : Nat} (compiled : rows.mapM (routineUsing Extensions.reader dir) = some defs)
    (inside : i < rows.length) :
    ∃ pair defn, rows[i]? = some pair ∧ defs[i]? = some defn ∧
      routineUsing Extensions.reader dir pair = some defn := by
  induction rows generalizing i defs with
  | nil => contradiction
  | cons row rows ih =>
    rw [List.mapM_cons] at compiled
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at compiled
    obtain ⟨r, first, rest, more, rfl⟩ := compiled
    cases i with
    | zero => exact ⟨row, r, rfl, rfl, first⟩
    | succ i => exact ih more (Nat.lt_of_succ_lt_succ inside)

theorem preflightDecision.target {program : Bytes} {work : Work} {dir : ReleaseControl.Directory}
    {cost : Nat} {id arity : UInt8}
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (inputs : (arities dir)[id.toNat]? = some arity) :
    ∃ defs first wire defn, definitionsUsing Extensions.reader dir = some (.ready defs) ∧
      (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire) ∧
      defs[id.toNat]? = some defn ∧ routineUsing Extensions.reader dir (first,wire) = some defn := by
  obtain ⟨_, defs, _, _, _, ready, _⟩ := preflightDecision.complete live
  have facts := NanoBase.DirectorySpans.facts parsed
  have ok := (List.getElem?_eq_some_iff.mp inputs).choose
  rw [arities, List.length_map, facts.arities] at ok
  have compiled := (ready_iff Extensions.reader dir _ defs).mp ready
  obtain ⟨⟨first,wire⟩, defn, row, found, result⟩ := compiledAt (i := id.toNat) compiled
    (by rw [List.length_zip, facts.starts, Nat.min_self]; exact ok)
  exact ⟨defs, first, wire, defn, ready, row, found, result⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
