import RegScript.ExecutionRange
import RegScript.ReleaseLocations
import RegScript.CSourceReleasePublic
import RegScript.Extensions.Instructions
import RegScript.ZstdPageRead

/-! Replay the active instruction set against the P2 page reader. Only
executed fields advance the frontier. Preflight examines every branch
and routine without issuing reads. -/
namespace RegScript.ExecutionReads
open ReleaseControl
open NanoBase.DirectorySpans (Plan)
open Zstd.PageRead

private theorem activeBatch : BatchWire Extensions.reader := by
  intro d definition loops h tail rest b got
  unfold Extensions.reader at got
  split at got
  · obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp got
    contradiction
  · rcases Extensions.Alu.scan_cases got with ⟨old,_⟩ | bad | ⟨_,_,_,_,bad,_,_⟩
    · exact batch_wire _ _ _ _ _ _ _ old
    · cases bad
    · cases bad

private theorem activeRange_projects {e : Effects σ} {call : Invoke σ} {plain : ReleaseControl.Invoke σ}
    (calls : ∀ os i id st, Projects (call os i id st) (plain os i id st))
    (base : Nat) {d : Directory} {definition : Option Nat} {wire : Bytes} {code : List Instr}
    (parsed : scan d definition wire Extensions.reader = .code code)
    (ords : List Nat) (ifs : Nat) (s : σ) :
    Projects (range base d definition e plain call wire.length 0 ⟨0,0⟩ wire ords ifs s Extensions.reader)
      (execList e plain ords ifs s code) := by
  rw [ReleaseReplay.range_eq d definition e plain _ _ _ _ [] _ parsed ords ifs s]
  exact range_projects activeBatch calls _ _ _ _ _ _ _ _ _ _

/-- Reuse the decoded directory's routine bytes. Aliases share their
original physical span, even when their argument lists differ. -/
private def activeInvokeFuel (p : Plan) (d : Directory) (defs : List Routine)
    (e : Effects σ) : Nat → Invoke σ
  | 0, _, _, _, _ => original none
  | fuel+1, ords, ifs, id, s => do
    let r ← original defs[id]?
    let loc ← original p.routines[id]?
    let wire ← original d.routines[id]?
    original (guard (r.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
      r.peak.branches + ifs ≤ RoutineDepth.conditionalLimit))
    range loc.start d (some loc.start) (e.callee id) (ReleaseControl.invokeFuel e defs fuel)
      (activeInvokeFuel p d defs e fuel) wire.length 0 ⟨0,0⟩ wire ords ifs s Extensions.reader

private theorem activeInvoke_projects (program : Bytes) (p : Plan) (defs : List Routine) (e : Effects σ)
    (scanned : definitionsUsing Extensions.reader (ReleaseLocations.directory program p) = some (.ready defs))
    (fuel : Nat) (ords : List Nat) (ifs id : Nat) (s : σ) :
    Projects (activeInvokeFuel p (ReleaseLocations.directory program p) defs e fuel ords ifs id s)
      (ReleaseControl.invokeFuel e defs fuel ords ifs id s) := by
  have compiled := (ready_iff _ _ _ _).mp scanned
  induction fuel generalizing ords ifs id s with
  | zero => exact .lift _
  | succ fuel ih =>
    rw [activeInvokeFuel, ReleaseControl.invokeFuel]
    refine Projects.bind (.lift _) ?_
    intro r found
    rw [ReleaseLocations.located_lookup compiled] at found
    obtain ⟨loc, here, checked⟩ := Option.bind_eq_some_iff.mp found
    rw [here, ReleaseLocations.routine_lookup, here, Option.map_some]
    apply Projects.bind (.lift _) (y := fun _ => _)
    intro _ eq
    cases eq
    apply Projects.bind (.lift _) (y := fun _ => _)
    intro _ eq
    cases eq
    refine Projects.bind (.lift _) ?_
    intro _ _
    unfold routineUsing at checked
    split at checked <;> try contradiction
    rename_i code parsed
    cases checked
    exact activeRange_projects ih _ parsed _ _ _

def activeBody (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (program stream : Bytes)
    (remaining : Nat) : Run ReleaseMachine.State := do
  let (p, charge) ← original (ReleaseLocations.parse program)
  let d := ReleaseLocations.directory program p
  original (guard (charge ≤ remaining))
  let start := ReleaseInterpreter.initial d stream (remaining - charge)
  let .ready defs ← original (definitionsUsing Extensions.reader d) | pure start
  match scan d none d.main Extensions.reader with
  | .invalid => original none
  | .success => pure start
  | .code _ =>
    let e := (Extensions.services ctx {host with program}).located d
    let final ← range p.main.start d none e (ReleaseControl.invoke e defs)
      (activeInvokeFuel p d defs e defs.length) d.main.length 0 ⟨0,0⟩ d.main [] 0 start Extensions.reader
    original (guard final.stream.isEmpty)
    return final

theorem activeBody_projects (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (program stream : Bytes) (remaining : Nat) :
    Projects (activeBody ctx host program stream remaining)
      (Extensions.run ctx host program stream remaining) := by
  rw [activeBody, Extensions.run, ReleaseInterpreter.runWithEffects, ← ReleaseLocations.parse_eq]
  simp only [Option.map_eq_bind, bind, Option.bind_assoc]
  refine Projects.bind (.lift _) ?_
  rintro ⟨p, charge⟩ _
  refine Projects.bind (.lift _) ?_
  intro _ _
  refine Projects.bind (.lift _) ?_
  intro admission scanned
  cases admission with
  | success => exact .ret _
  | ready defs =>
    dsimp only
    cases parsed : scan (ReleaseLocations.directory program p) none
        (ReleaseLocations.directory program p).main Extensions.reader with
    | invalid => exact .lift _
    | success => exact .ret _
    | code _ =>
      refine Projects.bind (activeRange_projects
        (activeInvoke_projects program p defs _ scanned defs.length) _ parsed _ _ _) ?_
      intro final _
      exact Projects.bind (.lift _) (fun _ _ => .ret _)

def activeRun (ctx : Extensions.TxGet.Context) (schedule : Option ByteArray) :
    CSource.ReleasePublic.Body := fun host program stream remaining =>
  match schedule with
  | none => Extensions.run ctx host program stream remaining
  | some tape =>
    let size := program.length
    let expiry := expiryTable tape size
    (activeBody ctx host program stream remaining (spanWith expiry size) 0).map Prod.fst

theorem activeRun_success (ctx : Extensions.TxGet.Context) (schedule : Option ByteArray)
    (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) (s : ReleaseMachine.State)
    (ok : activeRun ctx schedule host program stream remaining = some s) :
    Extensions.run ctx host program stream remaining = some s := by
  cases schedule with
  | none => exact ok
  | some tape =>
    rw [activeRun] at ok
    obtain ⟨⟨_,_⟩, accepted, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact (activeBody_projects ctx host program stream remaining).accept accepted

theorem activeUnrestricted (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (program stream : Bytes) (remaining f : Nat) :
    (activeBody ctx host program stream remaining (fun cursor _ _ => some cursor) f).map Prod.fst =
      Extensions.run ctx host program stream remaining :=
  (activeBody_projects ctx host program stream remaining).erase f

end RegScript.ExecutionReads
