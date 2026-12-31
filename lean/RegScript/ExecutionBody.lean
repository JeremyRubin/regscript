import RegScript.ExecutionRange
import RegScript.ReleaseLocations
import RegScript.CSourceReleaseReplay

/-! Attach absolute code ranges to the release replay. Structural scans
have no access to the reader. -/
namespace RegScript.ExecutionReads
open ReleaseControl
open NanoBase.DirectorySpans (Plan)
open ReleaseReplay (Definition)

/-- Recurse on the number of routine entries that may still be active.
An alias retains its stored span, even when its arity differs. -/
def invokeFuel (p : Plan) (d : Directory) (defs : List (Definition d))
    (e : Effects σ) : Nat → Invoke σ
  | 0, _, _, _, _ => original none
  | fuel+1, ords, ifs, id, s => do
    let defn ← original defs[id]?
    let loc ← original p.routines[id]?
    original (guard (defn.summary.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
      defn.summary.peak.branches + ifs ≤ RoutineDepth.conditionalLimit))
    range loc.start d (some defn.start) (e.callee id)
      (ReleaseReplay.invokeFuel e d defs fuel) (invokeFuel p d defs e fuel)
      defn.bytes.length 0 ⟨0,0⟩ defn.bytes ords ifs s

def invoke (p : Plan) (d : Directory) (defs : List (Definition d)) (e : Effects σ) : Invoke σ :=
  invokeFuel p d defs e defs.length

def execute (p : Plan) (d : Directory) (defs : List (Definition d))
    (e : Effects σ) (start : σ) : Run σ :=
  range p.main.start d none e (ReleaseReplay.invoke e d defs) (invoke p d defs e)
    d.main.length 0 ⟨0,0⟩ d.main [] 0 start

def body (host : ReleaseMachine.Host) (program stream : Bytes)
    (remaining : Nat) : Run ReleaseMachine.State := do
  let (p, charge) ← original (ReleaseLocations.parse program)
  let d := ReleaseLocations.directory program p
  original (guard (charge ≤ remaining))
  match ← original (ReleaseDirectory.scanRows (ReleaseReplay.definition d) (ReleaseDirectory.routineMarker d)
      d (remaining-charge) (d.starts.2.zip d.routines)) with
  | .marker dir left => return ReleaseInterpreter.initial dir stream left
  | .ready a =>
    let start := ReleaseInterpreter.initial d stream a.remaining
    match scan d none d.main with
    | .invalid => original none
    | .success => pure start
    | .code _ =>
      let e := (ReleaseReplay.sourceEffects {host with program}).located d
      let final ← execute p d a.summaries e start
      original (guard final.stream.isEmpty)
      return final

theorem invoke_projects (program : Bytes) (p : Plan)
    (defs : List (Definition (ReleaseLocations.directory program p))) (e : Effects σ)
    (scanned : let d := ReleaseLocations.directory program p
               (d.starts.2.zip d.routines).mapM (ReleaseReplay.definition d) = some defs)
    (ords : List Nat) (ifs id : Nat) (s : σ) :
    let d := ReleaseLocations.directory program p
    Projects (invoke p d defs e ords ifs id s)
      (ReleaseReplay.invoke e d defs ords ifs id s) := by
  dsimp only
  unfold invoke ReleaseReplay.invoke
  generalize defs.length = fuel
  induction fuel generalizing ords ifs id s with
  | zero => exact .lift _
  | succ fuel ih =>
    rw [invokeFuel,ReleaseReplay.invokeFuel]
    refine Projects.bind (Projects.lift _) ?_
    intro defn found
    rw [ReleaseLocations.located_lookup scanned] at found
    obtain ⟨loc,here,_⟩ := Option.bind_eq_some_iff.mp found
    rw [here]
    apply Projects.bind (Projects.lift _) (y := fun _ => _)
    intro _ _
    refine Projects.bind (Projects.lift _) ?_
    intro _ _
    exact range_projects ReleaseControl.batch_wire ih _ _ _ _ _ _ _ _ _ _

private theorem replay (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    ReleaseInterpreter.run host program stream remaining = (do
      let (p, charge) ← ReleaseLocations.parse program
      let d := ReleaseLocations.directory program p
      guard (charge ≤ remaining)
      match ← ReleaseDirectory.scanRows (ReleaseReplay.definition d) (ReleaseDirectory.routineMarker d)
          d (remaining-charge) (d.starts.2.zip d.routines) with
      | .marker dir left => return ReleaseInterpreter.initial dir stream left
      | .ready a =>
        let start := ReleaseInterpreter.initial d stream a.remaining
        match scan d none d.main with
        | .invalid => none
        | .success => some start
        | .code _ =>
          let e := (ReleaseReplay.sourceEffects {host with program}).located d
          let final ← ReleaseReplay.range d none e (ReleaseReplay.invoke e d a.summaries)
            d.main.length 0 ⟨0,0⟩ d.main [] 0 start
          guard final.stream.isEmpty
          return final) := by
  rw [← ReleaseReplay.body_eq, ReleaseReplay.body, ReleaseDirectory.withDirectory_eq, ← ReleaseLocations.parse_eq]
  cases h : ReleaseLocations.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨p, charge⟩ := pair
    simp only [Option.map_some, bind, Option.bind_some]
    rfl

private theorem rowsReady {d : Directory} {n : Nat} {xs : List (Nat × Bytes)}
    {a : ReleaseDirectory.Scanned (Definition d)}
    (ok : ReleaseDirectory.scanRows (ReleaseReplay.definition d) (ReleaseDirectory.routineMarker d) d n xs =
      some (.ready a)) : xs.mapM (ReleaseReplay.definition d) = some a.summaries := by
  induction xs generalizing a with
  | nil => cases ok;rfl
  | cons b bs ih =>
    rw [ReleaseDirectory.scanRows] at ok
    rw [List.mapM_cons]
    split at ok
    · split at ok <;> cases ok
    · rename_i row read
      obtain ⟨result,found,eq⟩ := Option.map_eq_some_iff.mp ok
      cases result with
      | marker => cases eq
      | ready next => cases eq;rw [read,ih found];rfl

/-- Erasing a total reader recovers every interpreter outcome. With
page checks enabled, success still implies exactly the same full state. -/
theorem body_projects (host : ReleaseMachine.Host) (program stream : Bytes)
    (remaining : Nat) : Projects (body host program stream remaining)
      (ReleaseInterpreter.run host program stream remaining) := by
  rw [body, replay]
  refine Projects.bind (Projects.lift _) ?_
  rintro ⟨p,charge⟩ _
  refine Projects.bind (Projects.lift _) ?_
  intro _ _
  refine Projects.bind (Projects.lift _) ?_
  intro admission scanned
  cases admission with
  | marker => exact .ret _
  | ready a =>
    have defs := rowsReady scanned
    dsimp only
    cases scan (ReleaseLocations.directory program p) none (ReleaseLocations.directory program p).main with
    | invalid => exact .lift _
    | success => exact .ret _
    | code _ =>
      refine Projects.bind (range_projects ReleaseControl.batch_wire
        (invoke_projects program p a.summaries _ defs) _ _ _ _ _ _ _ _ _ _) ?_
      intro final _
      exact Projects.bind (Projects.lift _) (fun _ _ => .ret _)

end RegScript.ExecutionReads
