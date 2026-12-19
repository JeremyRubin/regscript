import RegScript.ExecutionRange
import RegScript.ReleaseLocations
import RegScript.CSourceReleaseReplay

/-! Attach absolute code ranges to the release replay. Structural scans
and the main SIGSITE layout calculation have no access to the reader. -/
namespace RegScript.ExecutionReads
open ReleaseControl
open NanoBase.DirectorySpans (Plan)
open ReleaseReplay (Definition)

def invoke (watch : Reader) (p : Plan) (d : Directory) (defs : List Definition)
    (e : Effects σ) : Invoke σ := fun ords ifs id s => do
  let defn ← original defs[id]?
  let loc ← original p.routines[id]?
  original (guard (defn.summary.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
    defn.summary.peak.branches + ifs ≤ RoutineDepth.conditionalLimit))
  range watch loc.start d true e (fun _ _ _ _ => none) (fun _ _ _ _ => original none)
    defn.bytes.length 0 ⟨0,0⟩ defn.bytes ords ifs s

def execute (watch : Reader) (p : Plan) (d : Directory) (defs : List Definition)
    (e : Effects σ) (start : σ) : Run σ :=
  range watch p.main.start d false e (ReleaseReplay.invoke e d defs) (invoke watch p d defs e)
    d.main.length 0 ⟨0,0⟩ d.main [] 0 start

def body (watch : Reader) (host : ReleaseMachine.Host) (program stream : Bytes)
    (remaining : Nat) : Run ReleaseMachine.State := do
  let (p, charge) ← original (ReleaseLocations.parse program)
  let d := ReleaseLocations.directory program p
  original (guard (charge ≤ remaining))
  let defs ← original (d.routines.mapM ReleaseReplay.definition)
  let start : ReleaseMachine.State := {
    banks := d.banks.map ReleaseInterpreter.freshBank, stream, remaining := remaining-charge }
  match scan d false d.main with
  | .invalid => original none
  | .success => pure start
  | .code main =>
    let code := layoutCode main
    let siteAt := fun ords off => (VM.ExecFrame.mk code d.main.length ords).siteAt off
    let lexical := {host with mainSize := d.main.length, siteAt}
    let e := ReleaseReplay.sourceEffects lexical
    let final ← execute watch p d defs e start
    original (guard final.stream.isEmpty)
    return final

variable {watch : Reader} {fail : Prop}

theorem invoke_projects (ok : Reads fail watch) (program : Bytes) (p : Plan)
    (defs : List Definition) (e : Effects σ)
    (scanned : (ReleaseLocations.directory program p).routines.mapM ReleaseReplay.definition = some defs)
    (ords : List Nat) (ifs id : Nat) (s : σ) :
    let d := ReleaseLocations.directory program p
    Projects fail (invoke watch p d defs e ords ifs id s)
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
  exact range_projects ok (fun _ _ _ _ => .lift _) _ _ _ _ _ _ _ _ _ _

private theorem replay (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    ReleaseInterpreter.run host program stream remaining = (do
      let (p, charge) ← ReleaseLocations.parse program
      let d := ReleaseLocations.directory program p
      guard (charge ≤ remaining)
      let defs ← d.routines.mapM ReleaseReplay.definition
      let start : ReleaseMachine.State := {
        banks := d.banks.map ReleaseInterpreter.freshBank, stream, remaining := remaining-charge }
      match scan d false d.main with
      | .invalid => none
      | .success => some start
      | .code main =>
        let code := layoutCode main
        let siteAt := fun ords off => (VM.ExecFrame.mk code d.main.length ords).siteAt off
        let e := ReleaseReplay.sourceEffects {host with mainSize := d.main.length, siteAt}
        let final ← ReleaseReplay.range d false e (ReleaseReplay.invoke e d defs)
          d.main.length 0 ⟨0,0⟩ d.main [] 0 start
        guard final.stream.isEmpty
        return final) := by
  rw [← ReleaseReplay.body_eq, ReleaseReplay.body, ReleaseDirectory.native_admit_eq,
    ReleaseDirectory.admit, ← ReleaseLocations.parse_eq]
  cases h : ReleaseLocations.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨p, charge⟩ := pair
    simp only [Option.map_some, bind, Option.bind_some, Option.bind_assoc]
    rfl

/-- Erasing a total reader recovers every interpreter outcome. With
page checks enabled, success still implies exactly the same full state. -/
theorem body_projects (ok : Reads fail watch) (host : ReleaseMachine.Host) (program stream : Bytes)
    (remaining : Nat) : Projects fail (body watch host program stream remaining)
      (ReleaseInterpreter.run host program stream remaining) := by
  rw [body, replay]
  refine Projects.bind (Projects.lift _) ?_
  rintro ⟨p,charge⟩ _
  refine Projects.bind (Projects.lift _) ?_
  intro _ _
  refine Projects.bind (Projects.lift _) ?_
  intro defs scanned
  dsimp only
  cases scan (ReleaseLocations.directory program p) false (ReleaseLocations.directory program p).main with
  | invalid => exact .lift _
  | success => exact .ret _
  | code main =>
    refine Projects.bind (range_projects ok (invoke_projects ok program p defs _ scanned)
      _ _ _ _ _ _ _ _ _ _) ?_
    intro final _
    exact Projects.bind (Projects.lift _) (fun _ _ => .ret _)

end RegScript.ExecutionReads
