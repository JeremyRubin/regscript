import RegScript.CSource.ExecRange.Declared
import RegScript.ControlProjection

namespace RegScript.CSource.DeclaredWalk
open ReleaseControl (Invoke Effects Projects ProjectsCall Directory Instr)

private theorem raw_range (d : Directory) (defn : Bool) (wire : Bytes) (code : List Instr)
    (parsed : ReleaseControl.scan d defn wire = .code code) (e : Effects σ) (a : Invoke σ)
    (ords : List Nat) (ifs : Nat) (s : σ) :
    ReleaseReplay.range d defn e a wire.length 0 ⟨0,0⟩ wire ords ifs s =
      ReleaseControl.execList e a ords ifs s code :=
  (ReleaseReplay.range_eq d defn e a _ 0 _ _ [] code parsed ords ifs s).symm

theorem calls_project {view : σ → τ} {p : Effects σ} {q : Effects τ}
    (eq : Projects view p q) (d : Directory) (defs : List ReleaseReplay.Definition) :
    ProjectsCall view (ReleaseReplay.invoke p d defs) (ReleaseReplay.invoke q d defs) := by
  intro ords ifs id s
  unfold ReleaseReplay.invoke
  cases found : defs[id]? with
  | none => rfl
  | some defn =>
    by_cases fit : defn.summary.peak.loops+ords.length ≤ RoutineDepth.repeatLimit ∧
      defn.summary.peak.branches+ifs ≤ RoutineDepth.conditionalLimit
    · simp only [bind,Option.bind_some,guard,fit,pure]
      have scan := (checked_def d defn).1
      rw [raw_range _ _ _ _ scan,raw_range _ _ _ _ scan]
      exact ReleaseControl.list_project (eq.callee id) (fun _ _ _ _ => rfl) _ _ _ _
    · simp [guard,fit,failure,bind]

/-- The actual main and nested C loops operate on the projected machine
state throughout. The smaller replay is used only to observe their results. -/
theorem program_project {view : σ → τ} {p : Effects σ} {q : Effects τ}
    (eq : Projects view p q) (d : Directory) (defs : List ReleaseReplay.Definition)
    (bounded : ∀ defn ∈ defs,defn.bytes.length ≤ 4000000)
    (scratch : Driver.Scratch) (s : σ) (size : d.main.length ≤ 4000000) (code : List Instr)
    (parsed : ReleaseControl.scan d false d.main = .code code) :
    (main scratch p (call scratch p d (defs.map DeclaredBody.Def.ofChecked)) d s).map view =
      ReleaseReplay.range d false q (ReleaseReplay.invoke q d defs) d.main.length 0 ⟨0,0⟩ d.main [] 0 (view s) := by
  have status := ReleaseControl.scanBytes_eq d false d.main.length ⟨0,0⟩ 0 d.main []
  change _ = (ReleaseControl.scan d false d.main).status at status
  rw [parsed] at status
  rw [main_eq _ _ _ _ _ size status,call_eq _ _ _ _ bounded,raw_range _ _ _ _ parsed,raw_range _ _ _ _ parsed]
  exact ReleaseControl.list_project eq (calls_project eq d defs) _ _ _ _

end RegScript.CSource.DeclaredWalk
