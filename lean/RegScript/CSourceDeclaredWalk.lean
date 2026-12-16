import RegScript.CSourceExecInvocation
import RegScript.CSourceDeclaredBody

namespace RegScript.CSource.DeclaredWalk
open ReleaseControl (Directory Effects Invoke)
open ExecRange (Machine)
open Driver (Scratch)

private theorem deterministic {step : σ → Driver.Status × σ} {l : Driver.Loop} {a : σ}
    {u v : Driver.Status × σ} (first : Driver.Runs l step a u) (second : Driver.Runs l step a v) : u = v := by
  induction first generalizing v with
  | stop f done => cases second with
    | stop g _ => grind
    | again g more _ => grind
  | again f more _ ih => cases second with
    | stop g done => grind
    | again g _ tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (f.symm.trans g)
      exact ih tail

private theorem main_unique {start : ι → σ} {step : σ → Driver.Status × σ} {x : ι} {u v}
    (first : Driver.CallsWalk start step x u) (second : Driver.CallsWalk start step x v) : u = v := by
  obtain ⟨loop,found,trace⟩ := first
  obtain ⟨other,also,trace'⟩ := second
  cases Option.some.inj (found.symm.trans also)
  exact deterministic trace trace'

private theorem callee_unique {floor : Nat} {step : ExecRange.Transition σ} {s : Machine σ} {a b}
    (first : ExecRange.Callee floor step s a) (second : ExecRange.Callee floor step s b) : a = b := by
  induction first generalizing b with
  | done stop => cases second <;> grind
  | fail more f => cases second <;> grind
  | more more f _ ih =>
    cases second with
    | done => contradiction
    | fail _ g => grind
    | more _ g tail =>
      have eq := Option.some.inj (f.symm.trans g)
      cases eq
      exact ih tail

/-- Observe only a return from the source loop. Its termination and the
inaccessibility of an undefined step are proved on every reachable input. -/
private noncomputable def result (p : α → Prop) : Option α := by
  classical
  exact if h : ∃ out,p out then some h.choose else none

private theorem result_eq {p : α → Prop} {out : α} (h : p out)
    (unique : ∀ y,p y → y = out) : result p = some out := by
  classical
  have yes : ∃ v,p v := ⟨out,h⟩
  simp [result,yes,unique _ yes.choose_spec]

noncomputable def call (scratch : Scratch) (e : Effects σ) (d : Directory) (defs : List DeclaredBody.Def) :
    Invoke σ := fun ords ifs id s => do
  let defn ← defs[id]?
  guard (defn.peak.loops+ords.length ≤ RoutineDepth.repeatLimit ∧
    defn.peak.branches+ifs ≤ RoutineDepth.conditionalLimit)
  let step := ReleaseExecHeader.step e (fun _ _ _ _ => none) d true ords defn.bytes
  let start := ExecRange.startRoutine defn.bytes scratch ords ifs s
  let value ← result (ExecRange.Callee (ifs+ords.length) step start)
  value

theorem checked_def (d : Directory) (x : ReleaseReplay.Definition) :
    ReleaseControl.scan d true x.bytes = .code x.summary.code ∧
      x.summary.peak = RoutineDepth.bounds (ReleaseControl.traceList ⟨0,0⟩ x.summary.code) := by
  have eq := x.checked
  rw [← ReleaseControl.routine_independent d] at eq
  unfold ReleaseControl.routine ReleaseControl.routineUsing at eq
  cases parsed : ReleaseControl.scan d true x.bytes with
  | invalid | success => rw [parsed] at eq; cases eq
  | code xs =>
    rw [parsed] at eq
    have same := Option.some.inj eq
    simp [←same]

theorem call_eq (scratch : Scratch) (e : Effects σ) (d : Directory) (defs : List ReleaseReplay.Definition)
    (bounded : ∀ defn ∈ defs,defn.bytes.length ≤ 4000000) :
    call scratch e d (defs.map DeclaredBody.Def.ofChecked) = ReleaseReplay.invoke e d defs := by
  funext ords ifs id s
  unfold call ReleaseReplay.invoke
  rw [List.getElem?_map]
  cases picked : defs[id]? with
  | none => rfl
  | some defn =>
    have size := bounded _ (List.mem_iff_getElem?.mpr ⟨id,picked⟩)
    obtain ⟨scan,peak⟩ := checked_def d defn
    by_cases fits : defn.summary.peak.loops+ords.length ≤ RoutineDepth.repeatLimit ∧
      defn.summary.peak.branches+ifs ≤ RoutineDepth.conditionalLimit
    · have walk := ExecRange.callRoutine e d defn.bytes defn.summary.code scratch ords ifs s size scan
        (by rw [peak] at fits; exact fits)
      simp only [bind,Option.map_some,Option.bind_some,DeclaredBody.Def.ofChecked,guard,fits,pure]
      rw [result_eq walk (fun _ other => callee_unique other walk)]
      rfl
    · simp [guard,bind,fits,failure,DeclaredBody.Def.ofChecked]

noncomputable def mainUsing (scratch : Scratch) (d : Directory) (s : σ)
    (step : ExecRange.Transition σ) : Option σ := do
  let total := fun c => (step c).getD (.invalid,c)
  let (tag,t) ← result (Driver.CallsWalk (ScanEngine.start d.main scratch) total s)
  guard (tag = .complete)
  return t.payload

noncomputable def main (scratch : Scratch) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : σ) : Option σ :=
  mainUsing scratch d s (ReleaseExecHeader.step e call d false [] d.main)

theorem main_eq (scratch : Scratch) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : σ) (size : d.main.length ≤ 4000000)
    (scanned : ReleaseControl.scanBytes d false d.main.length ⟨0,0⟩ d.main = .complete) :
    main scratch e call d s = ReleaseReplay.range d false e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s := by
  obtain ⟨tag,t,trace,obs⟩ := ExecRange.mainWalk e call d d.main scratch s (fun c => (.invalid,c)) size scanned
  dsimp only [main,mainUsing]
  rw [result_eq trace (fun _ other => main_unique other trace)]
  cases ans : ReleaseReplay.range d false e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s with
  | none => rw [ans] at obs; simp [obs,guard,failure]
  | some u => rw [ans] at obs; simp [obs.1,obs.2,guard]

end RegScript.CSource.DeclaredWalk
