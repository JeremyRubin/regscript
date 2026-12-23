import RegScript.ExecutionRange
import RegScript.ReleaseLocations
import RegScript.CSourceReleaseReplay

/-! Attach absolute code ranges to the release replay. Structural scans
have no access to the reader. -/
namespace RegScript.ExecutionReads
open ReleaseControl
open NanoBase.DirectorySpans (Plan)
open ReleaseReplay (Definition)

def invoke (p : Plan) (d : Directory) (defs : List Definition)
    (e : Effects σ) : Invoke σ := fun ords ifs id s => do
  let defn ← original defs[id]?
  let loc ← original p.routines[id]?
  original (guard (defn.summary.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
    defn.summary.peak.branches + ifs ≤ RoutineDepth.conditionalLimit))
  range loc.start d true (e.callee id) (fun _ _ _ _ => none) (fun _ _ _ _ => original none)
    defn.bytes.length 0 ⟨0,0⟩ defn.bytes ords ifs s

def execute (p : Plan) (d : Directory) (defs : List Definition)
    (e : Effects σ) (start : σ) : Run σ :=
  range p.main.start d false e (ReleaseReplay.invoke e d defs) (invoke p d defs e)
    d.main.length 0 ⟨0,0⟩ d.main [] 0 start

def body (host : ReleaseMachine.Host) (program stream : Bytes)
    (remaining : Nat) : Run ReleaseMachine.State := do
  let (p, charge) ← original (ReleaseLocations.parse program)
  let d := ReleaseLocations.directory program p
  original (guard (charge ≤ remaining))
  match ← original (ReleaseDirectory.scanRows ReleaseReplay.definition ReleaseDirectory.routineMarker
      d (remaining-charge) d.routines) with
  | .marker dir left => return {banks := dir.banks.map ReleaseInterpreter.freshBank,stream,remaining := left}
  | .ready a =>
    let d := a.directory
    let defs := a.summaries
    let start : ReleaseMachine.State := {
      banks := d.banks.map ReleaseInterpreter.freshBank, stream, remaining := a.remaining }
    match scan d false d.main with
    | .invalid => original none
    | .success => pure start
    | .code _ =>
      let e := (ReleaseReplay.sourceEffects {host with program}).located d
      let final ← execute p d defs e start
      original (guard final.stream.isEmpty)
      return final

theorem invoke_projects (program : Bytes) (p : Plan)
    (defs : List Definition) (e : Effects σ)
    (scanned : (ReleaseLocations.directory program p).routines.mapM ReleaseReplay.definition = some defs)
    (ords : List Nat) (ifs id : Nat) (s : σ) :
    let d := ReleaseLocations.directory program p
    Projects (invoke p d defs e ords ifs id s)
      (ReleaseReplay.invoke e d defs ords ifs id s) := by
  unfold invoke ReleaseReplay.invoke
  refine Projects.bind (Projects.lift _) ?_
  intro defn found
  rw [ReleaseLocations.scanned_lookup scanned] at found
  obtain ⟨loc,here,_⟩ := Option.bind_eq_some_iff.mp found
  rw [here]
  apply Projects.bind (Projects.lift _) (y := fun _ => _)
  intro _ _
  refine Projects.bind (Projects.lift _) ?_
  intro _ _
  exact range_projects (fun _ _ _ _ => .lift _) _ _ _ _ _ _ _ _ _ _

private theorem replay (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    ReleaseInterpreter.run host program stream remaining = (do
      let (p, charge) ← ReleaseLocations.parse program
      let d := ReleaseLocations.directory program p
      guard (charge ≤ remaining)
      match ← ReleaseDirectory.scanRows ReleaseReplay.definition ReleaseDirectory.routineMarker
          d (remaining-charge) d.routines with
      | .marker dir left => return {banks := dir.banks.map ReleaseInterpreter.freshBank,stream,remaining := left}
      | .ready a =>
        let d := a.directory
        let defs := a.summaries
        let start : ReleaseMachine.State := {
          banks := d.banks.map ReleaseInterpreter.freshBank, stream, remaining := a.remaining }
        match scan d false d.main with
        | .invalid => none
        | .success => some start
        | .code _ =>
          let e := (ReleaseReplay.sourceEffects {host with program}).located d
          let final ← ReleaseReplay.range d false e (ReleaseReplay.invoke e d defs)
            d.main.length 0 ⟨0,0⟩ d.main [] 0 start
          guard final.stream.isEmpty
          return final) := by
  rw [← ReleaseReplay.body_eq, ReleaseReplay.body, ReleaseDirectory.preflight_eq, ← ReleaseLocations.parse_eq]
  cases h : ReleaseLocations.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨p, charge⟩ := pair
    simp only [Option.map_some, bind, Option.bind_some, Option.bind_assoc]
    rfl

private theorem rowsReady {d : Directory} {n : Nat} {xs : List Bytes}
    {a : ReleaseDirectory.Scanned Definition}
    (ok : ReleaseDirectory.scanRows ReleaseReplay.definition ReleaseDirectory.routineMarker d n xs =
      some (.ready a)) : xs.mapM ReleaseReplay.definition = some a.summaries := by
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
    have dir := (ReleaseDirectory.scanRows_ready scanned).1
    dsimp only
    rw [dir]
    cases scan (ReleaseLocations.directory program p) false (ReleaseLocations.directory program p).main with
    | invalid => exact .lift _
    | success => exact .ret _
    | code _ =>
      refine Projects.bind (range_projects (invoke_projects program p a.summaries _ defs)
        _ _ _ _ _ _ _ _ _ _) ?_
      intro final _
      exact Projects.bind (Projects.lift _) (fun _ _ => .ret _)

end RegScript.ExecutionReads
