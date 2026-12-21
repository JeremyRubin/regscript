import RegScript.CSourceDeclaredPreflight
import RegScript.CSourceDeclaredWorkspace
import RegScript.CSource.Batch.Measure
import RegScript.ReleaseSite

namespace RegScript.CSource.DeclaredBody
open ReleaseControl (Directory Effects Invoke)
open Driver (Scratch)

def invoke (e : Effects σ) (d : Directory) (defs : List Def) : Invoke σ :=
  fun ords ifs id s => do
    let defn ← defs[id]?
    guard (defn.peak.loops+ords.length ≤ RoutineDepth.repeatLimit ∧
      defn.peak.branches+ifs ≤ RoutineDepth.conditionalLimit)
    ReleaseReplay.range d true e (fun _ _ _ _ => none) defn.bytes.length 0 ⟨0,0⟩ defn.bytes ords ifs s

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
  let a ← ReleaseDirectory.nativeAdmit (definition scratch) ticks program
  let d := a.directory
  match classify scratch d with
  | .marker => return {banks := d.banks.map ReleaseInterpreter.freshBank,stream,remaining := a.remaining}
  | .complete =>
    let cursors ← BatchScratch.measure d d.main.length ⟨0,0⟩ d.main 0
    let arena ← DeclaredWorkspace.backing workspace (d.banks.any ReleaseDirectory.Bank.array) cursors d.bankBytes
    let fresh : DeclaredBanks.Table := ⟨arena,d.banks.map DeclaredBanks.descriptor⟩
    let start : ReleaseMachine.State := {banks := fresh.view,stream,remaining := a.remaining}
    let lexical := {host with mainSize := d.main.length,siteAt := ReleaseSite.siteAt d}
    let e := ReleaseReplay.sourceEffects lexical
    let out ← ReleaseReplay.range d false e (invoke e d a.summaries) d.main.length 0 ⟨0,0⟩ d.main [] 0 start
    guard out.stream.isEmpty
    return out
  | _ => none

theorem run_eq (w : DeclaredWorkspace.Workspace) (available : w.available) (scratch : Scratch)
    (host : ReleaseMachine.Host) (program stream : Bytes) (ticks : Nat) (size : program.length ≤ 4000000) :
    run w scratch host program stream ticks = ReleaseInterpreter.run host program stream ticks := by
  rw [← ReleaseReplay.body_eq]
  unfold run ReleaseReplay.body
  simp only [ReleaseDirectory.native_admit_eq,ReleaseDirectory.admit]
  cases parsed : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    have span := ReleaseDirectory.slice_size parsed
    have mainLe := Nat.le_trans (span d.main (by simp)) size
    by_cases funded : cost ≤ ticks
    · simp only [bind,guard,funded,if_true,pure,Option.bind_some]
      rw [definitions_eq scratch d.routines (fun b mem => Nat.le_trans (span b (by simp [mem])) size)]
      cases defs : d.routines.mapM ReleaseReplay.definition with
      | none => rfl
      | some defs =>
        simp only [Option.map_some,Option.bind_some,classify_eq _ _ mainLe]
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
            rw [show ReleaseSite.siteAt d = (fun ords off => (VM.ExecFrame.mk (ReleaseControl.layoutCode code)
              d.main.length ords).siteAt off) from funext fun ords => funext (ReleaseSite.siteAt_eq d code scanned ords)]
    · simp [guard,funded,failure,bind]

end RegScript.CSource.DeclaredBody
