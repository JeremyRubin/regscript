import RegScript.CSource.ExecRange.Declared
import RegScript.ControlProjection

namespace RegScript.CSource.DeclaredWalk
open ReleaseControl (Invoke Effects Projects ProjectsCall Directory Instr)

private theorem raw_range (d : Directory) (defn : Option Nat) (wire : Bytes) (code : List Instr)
    (parsed : ReleaseControl.scan d defn wire = .code code) (e : Effects σ) (a : Invoke σ)
    (ords : List Nat) (ifs : Nat) (s : σ) :
    ReleaseReplay.range d defn e a wire.length 0 ⟨0,0⟩ wire ords ifs s =
      ReleaseControl.execList e a ords ifs s code :=
  (ReleaseReplay.range_eq d defn e a _ 0 _ _ [] code parsed ords ifs s).symm

theorem calls_project {view : σ → τ} {p : Effects σ} {q : Effects τ}
    (eq : Projects view p q) (d : Directory) (defs : List (ReleaseReplay.Definition d)) :
    ProjectsCall view (ReleaseReplay.invoke p d defs) (ReleaseReplay.invoke q d defs) := by
  rw [ReleaseReplay.invoke_eq,ReleaseReplay.invoke_eq]
  unfold ReleaseControl.invoke
  generalize defs.map ReleaseReplay.Definition.summary = routines
  generalize routines.length = fuel
  induction fuel with
  | zero => exact fun _ _ _ _ => rfl
  | succ fuel ih =>
    intro ords ifs id s
    rw [ReleaseControl.invokeFuel,ReleaseControl.invokeFuel]
    cases found : routines[id]? with
    | none => rfl
    | some defn =>
      by_cases fit : defn.peak.loops+ords.length ≤ RoutineDepth.repeatLimit ∧
        defn.peak.branches+ifs ≤ RoutineDepth.conditionalLimit
      · simp only [bind,Option.bind_some,guard,fit,pure]
        exact ReleaseControl.list_project (eq.callee id) ih _ _ _ _
      · simp [guard,fit,failure,bind]

/-- The actual main and nested C loops operate on the projected machine
state throughout. The smaller replay is used only to observe their results. -/
theorem program_project {view : σ → τ} {p : Effects σ} {q : Effects τ}
    (eq : Projects view p q) (d : Directory) (defs : List (ReleaseReplay.Definition d))
    (bounded : ∀ defn ∈ defs,defn.bytes.length ≤ 4000000)
    (scratch : Driver.Scratch) (s : σ) (size : d.main.length ≤ 4000000) (code : List Instr)
    (parsed : ReleaseControl.scan d none d.main = .code code) :
    (main scratch p (call scratch p d (defs.map DeclaredBody.Def.ofChecked)) d s).map view =
      ReleaseReplay.range d none q (ReleaseReplay.invoke q d defs) d.main.length 0 ⟨0,0⟩ d.main [] 0 (view s) := by
  have status := ReleaseControl.scanBytes_eq d none d.main.length ⟨0,0⟩ 0 d.main []
  change _ = (ReleaseControl.scan d none d.main).status at status
  rw [parsed] at status
  rw [main_eq _ _ _ _ _ size status,call_eq _ _ _ _ bounded ReleaseExecHeader.header
    (fun _ _ _ _ _ => ExecRange.standard _ _ _ _ _ _),raw_range _ _ _ _ parsed,raw_range _ _ _ _ parsed]
  exact ReleaseControl.list_project eq (calls_project eq d defs) _ _ _ _

end RegScript.CSource.DeclaredWalk
