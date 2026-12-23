import RegScript.CSourceDeclaredPreflight
import RegScript.CSourceDeclaredWorkspace
import RegScript.CSource.Batch.Measure

namespace RegScript.CSource.DeclaredBody
open ReleaseControl (Directory Effects Invoke)
open Driver (Scratch)

def invoke (e : Effects σ) (d : Directory) (defs : List Def) : Invoke σ :=
  fun ords ifs id s => do
    let defn ← defs[id]?
    guard (defn.peak.loops+ords.length ≤ RoutineDepth.repeatLimit ∧
      defn.peak.branches+ifs ≤ RoutineDepth.conditionalLimit)
    ReleaseReplay.range d true (e.callee id) (fun _ _ _ _ => none) defn.bytes.length 0 ⟨0,0⟩ defn.bytes ords ifs s

theorem invoke_eq (e : Effects σ) (d : Directory) (defs : List ReleaseReplay.Definition) :
    invoke e d (defs.map Def.ofChecked) = ReleaseReplay.invoke e d defs := by
  funext ords ifs id s
  unfold invoke ReleaseReplay.invoke
  rw [List.getElem?_map]
  cases found : defs[id]? <;> rfl

theorem definitions_eq (scratch : Scratch) (defs : List Bytes)
    (bounded : ∀ b ∈ defs,b.length ≤ 4000000) :
    defs.mapM (definition scratch) = (defs.mapM ReleaseReplay.definition).map (List.map Def.ofChecked) := by
  induction defs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.mapM_cons,List.mapM_cons,definition_eq _ _ (bounded _ (by simp)),
      ih (fun b hb => bounded b (by simp [hb]))]
    cases ReleaseReplay.definition head <;> cases tail.mapM ReleaseReplay.definition <;> rfl

/-- Source-level main entry. The first pass measures the largest cursor
array and determines marker/invalid/complete. Only COMPLETE clears the
registers and requests storage. The EXEC walker gets the immutable wire. -/
def run (workspace : DeclaredWorkspace.Workspace) (scratch : Scratch) (host : ReleaseMachine.Host)
    (program stream : Bytes) (ticks : Nat) : Option ReleaseMachine.State := do
  match ← ReleaseDirectory.preflight (definition scratch) (marker scratch) ticks program with
  | .marker d left => return {banks := d.banks.map ReleaseInterpreter.freshBank,stream,remaining := left}
  | .ready a =>
    let d := a.directory
    match classify scratch d with
    | .marker => return {banks := d.banks.map ReleaseInterpreter.freshBank,stream,remaining := a.remaining}
    | .complete =>
      let cursors ← BatchScratch.measure d d.main.length ⟨0,0⟩ d.main 0
      let arena ← DeclaredWorkspace.backing workspace (d.banks.any ReleaseDirectory.Bank.array) cursors d.bankBytes
      let fresh : DeclaredBanks.Table := ⟨arena,d.banks.map DeclaredBanks.descriptor⟩
      let start : ReleaseMachine.State := {banks := fresh.view,stream,remaining := a.remaining}
      let e := (ReleaseReplay.sourceEffects {host with program}).located d
      let out ← ReleaseReplay.range d false e (invoke e d a.summaries) d.main.length 0 ⟨0,0⟩ d.main [] 0 start
      guard out.stream.isEmpty
      return out
    | _ => none

theorem run_eq (w : DeclaredWorkspace.Workspace) (available : w.available) (scratch : Scratch)
    (host : ReleaseMachine.Host) (program stream : Bytes) (ticks : Nat) (size : program.length ≤ 4000000) :
    run w scratch host program stream ticks = ReleaseInterpreter.run host program stream ticks := by
  rw [← ReleaseReplay.body_eq]
  unfold run ReleaseReplay.body
  simp only [ReleaseDirectory.preflight_eq]
  cases parsed : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    have span := ReleaseDirectory.slice_size parsed
    have mainLe := Nat.le_trans (span d.main (by simp)) size
    by_cases funded : cost ≤ ticks
    · simp only [bind,guard,funded,if_true,pure,Option.bind_some]
      have bound (b) (mem : b ∈ d.routines) := Nat.le_trans (span b (by simp [mem])) size
      rw [← ReleaseDirectory.scanRows_map Def.ofChecked ReleaseReplay.definition ReleaseDirectory.routineMarker
        (definition scratch) (marker scratch) d (ticks-cost) d.routines
        (fun b mem => (definition_eq scratch b (bound b mem)).symm)
        (fun b mem => (marker_eq scratch b (bound b mem)).symm)]
      cases defs : ReleaseDirectory.scanRows ReleaseReplay.definition ReleaseDirectory.routineMarker d
          (ticks-cost) d.routines with
      | none => rfl
      | some admission =>
        cases admission with
        | marker => rfl
        | ready a =>
          obtain ⟨dir,remaining⟩ := ReleaseDirectory.scanRows_ready defs
          simp only [Option.map_some,Option.bind_some,ReleaseDirectory.Admission.map,dir,remaining,classify_eq _ _ mainLe]
          cases scanned : ReleaseControl.scan d false d.main with
          | invalid | success => rfl
          | code code =>
            simp only [ReleaseControl.Parsed.status,ReleaseRange.status,Driver.scanTag,
              BatchScratch.main_eq d code scanned,Option.bind_some]
            have ready := DeclaredWorkspace.start_eq parsed w available stream (ticks-cost) code scanned
            unfold DeclaredWorkspace.start at ready
            cases reserve : DeclaredWorkspace.backing w (d.banks.any ReleaseDirectory.Bank.array)
                 (BatchScratch.peak code) d.bankBytes with
            | none => rw [reserve] at ready; cases ready
            | some arena =>
              simp only [Option.bind_some, DeclaredWorkspace.backed_table reserve,
                DeclaredBanks.fresh_view, invoke_eq]
    · simp [guard,funded,failure,bind]

end RegScript.CSource.DeclaredBody
