import RegScript.CSourceDeclaredPreflight
import RegScript.CSourceDeclaredWorkspace

namespace RegScript.CSource.DeclaredBody
open ReleaseControl (Directory Effects Invoke)
open Driver (Scratch)

def invokeFuel (e : Effects σ) (d : Directory) (defs : List Def) : Nat → Invoke σ
  | 0, _, _, _, _ => none
  | fuel+1, ords, ifs, id, s => do
    let defn ← defs[id]?
    guard (defn.peak.loops+ords.length ≤ RoutineDepth.repeatLimit ∧
      defn.peak.branches+ifs ≤ RoutineDepth.conditionalLimit)
    ReleaseReplay.range d (some defn.start) (e.callee id) (invokeFuel e d defs fuel)
      defn.bytes.length 0 ⟨0,0⟩ defn.bytes ords ifs s

def invoke (e : Effects σ) (d : Directory) (defs : List Def) : Invoke σ :=
  invokeFuel e d defs defs.length

theorem invoke_eq (e : Effects σ) (d : Directory) (defs : List (ReleaseReplay.Definition d)) :
    invoke e d (defs.map Def.ofChecked) = ReleaseReplay.invoke e d defs := by
  unfold invoke ReleaseReplay.invoke
  rw [List.length_map]
  generalize defs.length = fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext ords ifs id s
    rw [invokeFuel,ReleaseReplay.invokeFuel,ih,List.getElem?_map]
    cases found : defs[id]? <;> rfl

theorem definitions_eq (scratch : Scratch) (d : Directory) (defs : List (Nat × Bytes))
    (bounded : ∀ b ∈ defs,b.2.length ≤ 4000000) :
    defs.mapM (definition scratch d) =
      (defs.mapM (ReleaseReplay.definition d)).map (List.map Def.ofChecked) := by
  induction defs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.mapM_cons,List.mapM_cons,definition_eq _ _ _ (bounded _ (by simp)),
      ih (fun b hb => bounded b (by simp [hb]))]
    simp only [ReleaseScan.standard]
    cases ReleaseReplay.definition d head <;> cases tail.mapM (ReleaseReplay.definition d) <;> rfl

theorem body_bound {program : Bytes} {d : Directory} {cost : Nat}
    (parsed : ReleaseDirectory.parse program = some (d,cost)) (size : program.length ≤ 4000000)
    (b : Nat × Bytes) (mem : b ∈ d.starts.2.zip d.routines) : b.2.length ≤ 4000000 :=
  Nat.le_trans (ReleaseDirectory.slice_size parsed b.2
    (List.mem_cons_of_mem _ (List.of_mem_zip mem).2)) size

/-- Project bytes supplied by the selected allocation directly. A
live array must already contain zeroes at this point. -/
def reservedTable (d : Directory) (m : BankStorage.Arena) : DeclaredBanks.Table :=
  ⟨DeclaredWorkspace.storageView d m,(DeclaredWorkspace.descriptors d).map DeclaredBanks.descriptor⟩

theorem reserved_eq {d : Directory} {w : DeclaredWorkspace.Workspace} {m : BankStorage.Arena}
    (got : DeclaredWorkspace.backing w (d.banks.any ReleaseDirectory.Bank.array)
      (DeclaredWorkspace.arenaBytes d) = some m) :
    reservedTable d m = DeclaredWorkspace.table d m := by
  unfold reservedTable DeclaredWorkspace.table DeclaredWorkspace.descriptors DeclaredWorkspace.storageView
  split
  · rfl
  · exact DeclaredWorkspace.backed_table got

/-- Only a complete scan initializes the workspace. The number of
ages is fixed by the directory and independent of the main body. -/
def run (workspace : DeclaredWorkspace.Workspace) (scratch : Scratch) (host : ReleaseMachine.Host)
    (program stream : Bytes) (ticks : Nat) : Option ReleaseMachine.State := do
  match ← ReleaseDirectory.preflight (definition scratch) (marker scratch) ticks program with
  | .marker d left => return ReleaseInterpreter.initial d stream left
  | .ready a =>
    let d := a.directory
    match classify scratch d with
    | .marker => return ReleaseInterpreter.initial d stream a.remaining
    | .complete =>
      let arena ← DeclaredWorkspace.backing workspace (d.banks.any ReleaseDirectory.Bank.array)
        (DeclaredWorkspace.arenaBytes d)
      let banks := reservedTable d arena
      let start : ReleaseMachine.State := {
        banks := banks.view
        stream := stream
        ages := List.replicate d.cursorBanks.length 0
        remaining := a.remaining }
      let e := (ReleaseReplay.sourceEffects {host with program}).located d
      let out ← ReleaseReplay.range d none e (invoke e d a.summaries) d.main.length 0 ⟨0,0⟩ d.main [] 0 start
      guard out.stream.isEmpty
      return out
    | _ => none

theorem run_eq (w : DeclaredWorkspace.Workspace) (available : w.available) (scratch : Scratch)
    (host : ReleaseMachine.Host) (program stream : Bytes) (ticks : Nat) (size : program.length ≤ 4000000) :
    run w scratch host program stream ticks = ReleaseInterpreter.run host program stream ticks := by
  rw [← ReleaseReplay.body_eq]
  unfold run ReleaseReplay.body
  rw [ReleaseDirectory.preflight_eq,ReleaseDirectory.withDirectory_eq]
  cases parsed : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    have mainLe := Nat.le_trans (ReleaseDirectory.slice_size parsed d.main (by simp)) size
    by_cases funded : cost ≤ ticks
    · simp only [bind,guard,funded,if_true,pure,Option.bind_some]
      rw [← ReleaseDirectory.scanRows_map Def.ofChecked (ReleaseReplay.definition d)
        (ReleaseDirectory.routineMarker d) (definition scratch d) (marker scratch d)
        d (ticks-cost) (d.starts.2.zip d.routines)
        (fun b mem => (definition_eq scratch d b (body_bound parsed size b mem)).symm)
        (fun b mem => (marker_eq scratch d b (body_bound parsed size b mem)).symm)]
      cases defs : ReleaseDirectory.scanRows (ReleaseReplay.definition d) (ReleaseDirectory.routineMarker d) d
          (ticks-cost) (d.starts.2.zip d.routines) with
      | none => rfl
      | some admission =>
        cases admission with
        | marker => rfl
        | ready a =>
          have dir := (ReleaseDirectory.scanRows_ready defs).1
          simp only [Option.map_some,Option.bind_some,ReleaseDirectory.Admission.map,dir,classify_eq _ _ mainLe,
            show ReleaseScan.standard.decode = ReleaseControl.frame from rfl]
          cases scanned : ReleaseControl.scan d none d.main with
          | invalid | success => rfl
          | code code =>
            obtain ⟨arena,reserve⟩ := DeclaredWorkspace.backing_exists parsed w available
            simp only [ReleaseControl.Parsed.status,ReleaseRange.status,Driver.scanTag,reserve,
              Option.bind_some,reserved_eq reserve,DeclaredWorkspace.initial_view,invoke_eq]
            rfl
    · simp [guard,funded,failure,bind]

end RegScript.CSource.DeclaredBody
