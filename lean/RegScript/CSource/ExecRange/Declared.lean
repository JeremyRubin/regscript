import RegScript.CSource.ExecRange.Invocation
import RegScript.CSourceDeclaredBody
import RegScript.CSource.Directory.Control

namespace RegScript.CSource.DeclaredWalk
open ReleaseControl (Directory Effects Invoke)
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

private theorem main_unique {step : σ → Option (Driver.Status × σ)} {s u v}
    (first : Walk.Returned step s u) (second : Walk.Returned step s v) : u = v := by
  cases u
  cases v
  simpa using deterministic first second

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

/-- The C parameters are bounded by the caller's live stack. Extend the
function to arbitrary mathematical depths by rejecting impossible callers
before conversion to machine words. -/
def fits (peak : RoutineDepth.Frames) (loops ifs : Nat) : Bool :=
  decide (loops ≤ 4 ∧ ifs ≤ 32) &&
    RoutineCall.guard32 RoutineCall.selected peak (ifs+loops).toUInt32 loops.toUInt32

/-- The outer option records whether the invocation was defined.
Missing descriptors and failed guard checks are ordinary rejections. -/
noncomputable def callSource (scratch : Scratch) (e : Effects σ) (d : Directory)
    (defs : List DeclaredBody.Def) (ords : List Nat) (ifs id : Nat) (s : σ) : Option (Option σ) :=
  match defs[id]? with
  | none => some none
  | some defn =>
    if fits defn.peak ords.length ifs then
      let step := ReleaseExecHeader.step e (fun _ _ _ _ => none) d true ords defn.bytes
      let start := RoutineCall.start defn.bytes scratch ords ifs s
      result (RoutineCall.Runs (ifs+ords.length) step start)
    else some none

noncomputable def call (scratch : Scratch) (e : Effects σ) (d : Directory) (defs : List DeclaredBody.Def) :
    Invoke σ := fun ords ifs id s => (callSource scratch e d defs ords ifs id s).join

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

theorem fits_eq (x : ReleaseReplay.Definition) (loops ifs : Nat) :
    fits x.summary.peak loops ifs = true ↔
      x.summary.peak.loops+loops ≤ RoutineDepth.repeatLimit ∧
      x.summary.peak.branches+ifs ≤ RoutineDepth.conditionalLimit := by
  let d := ReleaseControl.emptyDirectory
  obtain ⟨scan,peak⟩ := checked_def d x
  have accepted := ReleaseControl.scanBytes_eq d true x.bytes.length ⟨0,0⟩ 0 x.bytes []
  change _ = (ReleaseControl.scan d true x.bytes).status at accepted
  rw [scan] at accepted
  have bounds := (ReleaseControl.inherited_scan d x.bytes x.summary.code scan
    ⟨0,0⟩ (by decide) (by decide)).mpr accepted
  rw [peak]
  by_cases live : loops ≤ 4 ∧ ifs ≤ 32
  · rw [fits,decide_eq_true live,Bool.true_and,
      RoutineCall.selected_eq, RoutineCall.guard32_eq _ _ _ live.1 live.2 bounds.1 bounds.2,RoutineCall.allows_eq]
  · simp only [fits,live,decide_false,Bool.false_and,Bool.false_eq_true,false_iff]
    intro h
    exact live ⟨Nat.le_trans (Nat.le_add_left _ _) h.1,Nat.le_trans (Nat.le_add_left _ _) h.2⟩

theorem callSource_eq (scratch : Scratch) (e : Effects σ) (d : Directory)
    (defs : List ReleaseReplay.Definition) (bounded : ∀ defn ∈ defs,defn.bytes.length ≤ 4000000)
    (ords : List Nat) (ifs id : Nat) (s : σ) :
    callSource scratch e d (defs.map DeclaredBody.Def.ofChecked) ords ifs id s =
      some (ReleaseReplay.invoke e d defs ords ifs id s) := by
  unfold callSource ReleaseReplay.invoke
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
      simp only [bind,Option.map_some,Option.bind_some,DeclaredBody.Def.ofChecked,guard,fits_eq,fits,pure]
      exact result_eq walk (fun _ other => RoutineCall.unique other walk)
    · simp [guard,bind,fits_eq,fits,failure,DeclaredBody.Def.ofChecked]

theorem call_eq (scratch : Scratch) (e : Effects σ) (d : Directory) (defs : List ReleaseReplay.Definition)
    (bounded : ∀ defn ∈ defs,defn.bytes.length ≤ 4000000) :
    call scratch e d (defs.map DeclaredBody.Def.ofChecked) = ReleaseReplay.invoke e d defs := by
  funext ords ifs id s
  unfold call
  rw [callSource_eq scratch e d defs bounded]
  rfl

/-- A missing transition cannot be observed as a rejecting status.
The ordinary interpreter view below keeps just the script result. -/
noncomputable def mainUsing (scratch : Scratch) (d : Directory) (s : σ)
    (step : ExecRange.Transition σ) : Option (Option σ) := do
  let (tag,t) ← result (Walk.Returned step (Walk.start d.main scratch s))
  return if DequeControl.plan.complete tag then some t.payload else none

noncomputable def main (scratch : Scratch) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : σ) : Option σ :=
  (mainUsing scratch d s (ReleaseExecHeader.step e call d Walk.initial.definition [] d.main)).join

theorem mainUsing_eq (scratch : Scratch) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : σ) {reader : ExecRange.Transition σ}
    (agree : ExecRange.OnFrame e call d false [] d.main reader)
    (size : d.main.length ≤ 4000000)
    (scanned : ReleaseControl.scanBytes d false d.main.length ⟨0,0⟩ d.main = .complete) :
    mainUsing scratch d s (ReleaseExecHeader.stepWith reader) =
      some (ReleaseReplay.range d false e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s) := by
  obtain ⟨tag,t,trace,obs⟩ := ExecRange.mainWalk e call d d.main scratch s agree size scanned
  unfold mainUsing
  rw [result_eq trace (fun _ other => main_unique other trace)]
  cases ans : ReleaseReplay.range d false e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s with
  | none => rw [ans] at obs; simp [DequeControl.complete_eq,obs]
  | some u => rw [ans] at obs; simp [DequeControl.complete_eq,obs.1,obs.2]

theorem main_eq (scratch : Scratch) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : σ) (size : d.main.length ≤ 4000000)
    (scanned : ReleaseControl.scanBytes d false d.main.length ⟨0,0⟩ d.main = .complete) :
    main scratch e call d s = ReleaseReplay.range d false e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s := by
  rw [main,Walk.definition_eq,ReleaseExecHeader.step,
    mainUsing_eq scratch e call d s (ExecRange.standard _ _ _ _ _ _) size scanned]
  rfl

end RegScript.CSource.DeclaredWalk
