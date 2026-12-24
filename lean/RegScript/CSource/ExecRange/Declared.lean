import RegScript.CSource.Walk.Result
import RegScript.CSource.ExecRange.Invocation
import RegScript.CSourceDeclaredBody
import RegScript.CSource.Directory.Control

namespace RegScript.CSource.DeclaredWalk
open ReleaseControl (Directory Effects Invoke)
open Driver (Scratch)

/-- The C parameters are bounded by the caller's live stack. Extend the
function to arbitrary mathematical depths by rejecting impossible callers
before conversion to machine words. -/
def fits (peak : RoutineDepth.Frames) (loops ifs : Nat) : Bool :=
  decide (loops ≤ 4 ∧ ifs ≤ 32) &&
    RoutineCall.guard32 RoutineCall.selected peak (ifs+loops).toUInt32 loops.toUInt32

/-- The explicit return stack has one slot per routine. Each nested
invocation sees one fewer free slot. Returning restores the depth for
the next sibling, including the next record of a batch. -/
noncomputable def callSource (scratch : Scratch) (e : Effects σ) (d : Directory)
    (defs : List DeclaredBody.Def) : Nat → List Nat → Nat → Nat → σ → Option (Option σ)
  | 0, _, _, _, _ => some none
  | fuel+1, ords, ifs, id, s =>
    match defs[id]? with
    | none => some none
    | some defn =>
      if RoutineCall.selected.full (defs.length-(fuel+1)) defs.length then some none
      else if fits defn.peak ords.length ifs then
        let nested : Invoke σ := fun os depth target st =>
          (callSource scratch e d defs fuel os depth target st).join
        let step := ReleaseExecHeader.step (e.callee id) nested d (some defn.start) ords defn.bytes
        let start := RoutineCall.start defn.bytes scratch ords ifs s
        Walk.result (RoutineCall.Runs (ifs+ords.length) step start)
      else some none

noncomputable def call (scratch : Scratch) (e : Effects σ) (d : Directory) (defs : List DeclaredBody.Def) :
    Invoke σ := fun ords ifs id s => (callSource scratch e d defs defs.length ords ifs id s).join

theorem fits_eq {d : Directory} (x : ReleaseReplay.Definition d) (loops ifs : Nat) :
    fits x.summary.peak loops ifs = true ↔
      x.summary.peak.loops+loops ≤ RoutineDepth.repeatLimit ∧
      x.summary.peak.branches+ifs ≤ RoutineDepth.conditionalLimit := by
  obtain ⟨scan,peak⟩ := x.scan_eq
  have accepted := ReleaseControl.scanBytes_eq d (some x.start) x.bytes.length ⟨0,0⟩ 0 x.bytes []
  change _ = (ReleaseControl.scan d (some x.start) x.bytes).status at accepted
  rw [scan] at accepted
  have bounds := (ReleaseControl.inherited_scan d x.start x.bytes x.summary.code scan
    ⟨0,0⟩ (by decide) (by decide)).mpr accepted
  rw [peak]
  by_cases live : loops ≤ 4 ∧ ifs ≤ 32
  · rw [fits,decide_eq_true live,Bool.true_and,
      RoutineCall.selected_eq, RoutineCall.guard32_eq _ _ _ live.1 live.2 bounds.1 bounds.2,RoutineCall.allows_eq]
  · simp only [fits,live,decide_false,Bool.false_and,Bool.false_eq_true,false_iff]
    intro h
    exact live ⟨Nat.le_trans (Nat.le_add_left _ _) h.1,Nat.le_trans (Nat.le_add_left _ _) h.2⟩

theorem callSource_eq (scratch : Scratch) (e : Effects σ) (d : Directory)
    (defs : List (ReleaseReplay.Definition d)) (bounded : ∀ defn ∈ defs,defn.bytes.length ≤ 4000000)
    (fuel : Nat) (limit : fuel ≤ defs.length) (ords : List Nat) (ifs id : Nat) (s : σ) :
    callSource scratch e d (defs.map DeclaredBody.Def.ofChecked) fuel ords ifs id s =
      some (ReleaseReplay.invokeFuel e d defs fuel ords ifs id s) := by
  induction fuel generalizing ords ifs id s with
  | zero => rfl
  | succ fuel ih =>
    have nested : (fun os depth target st =>
        (callSource scratch e d (defs.map DeclaredBody.Def.ofChecked) fuel os depth target st).join) =
        ReleaseReplay.invokeFuel e d defs fuel := by
      funext os depth target st
      rw [ih (by omega)]
      rfl
    have room : RoutineCall.selected.full (defs.length-(fuel+1)) defs.length = false := by
      rw [RoutineCall.selected_eq,RoutineCall.available]
      omega
    rw [callSource,ReleaseReplay.invokeFuel,List.getElem?_map,List.length_map,room]
    cases picked : defs[id]? with
    | none => rfl
    | some defn =>
      have size := bounded _ (List.mem_iff_getElem?.mpr ⟨id,picked⟩)
      obtain ⟨scan,peak⟩ := defn.scan_eq
      by_cases fit : defn.summary.peak.loops+ords.length ≤ RoutineDepth.repeatLimit ∧
        defn.summary.peak.branches+ifs ≤ RoutineDepth.conditionalLimit
      · have walk := ExecRange.callRoutine (e.callee id) (ReleaseReplay.invokeFuel e d defs fuel)
          d defn.start defn.bytes defn.summary.code scratch ords ifs s size scan
          (by rw [peak] at fit; exact fit)
        simp only [bind,Option.map_some,Option.bind_some,DeclaredBody.Def.ofChecked,guard,fits_eq,
          fit,pure,Bool.false_eq_true,if_false,nested]
        exact Walk.result_eq walk (fun _ other => RoutineCall.unique other walk)
      · simp [guard,bind,fits_eq,fit,failure,DeclaredBody.Def.ofChecked]

theorem call_eq (scratch : Scratch) (e : Effects σ) (d : Directory) (defs : List (ReleaseReplay.Definition d))
    (bounded : ∀ defn ∈ defs,defn.bytes.length ≤ 4000000) :
    call scratch e d (defs.map DeclaredBody.Def.ofChecked) = ReleaseReplay.invoke e d defs := by
  funext ords ifs id s
  unfold call
  rw [List.length_map,callSource_eq scratch e d defs bounded _ (Nat.le_refl _)]
  rfl

/-- A missing transition cannot be observed as a rejecting status.
The ordinary interpreter view below keeps just the script result. -/
noncomputable def mainUsing (scratch : Scratch) (d : Directory) (s : σ)
    (step : ExecRange.Transition σ) : Option (Option σ) := do
  let (tag,t) ← Walk.result (Walk.Returned step (Walk.start d.main scratch s))
  return if DequeControl.plan.complete tag then some t.payload else none

noncomputable def main (scratch : Scratch) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : σ) : Option σ :=
  (mainUsing scratch d s (ReleaseExecHeader.step e call d (if Walk.initial.definition then some 0 else none) [] d.main)).join

theorem mainUsing_eq (scratch : Scratch) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : σ) {reader : ExecRange.Transition σ}
    (agree : ExecRange.OnFrame e call d none [] d.main reader)
    (size : d.main.length ≤ 4000000)
    (scanned : ReleaseControl.scanBytes d none d.main.length ⟨0,0⟩ d.main = .complete) :
    mainUsing scratch d s (ReleaseExecHeader.stepWith reader) =
      some (ReleaseReplay.range d none e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s) := by
  obtain ⟨tag,t,trace,obs⟩ := ExecRange.mainWalk e call d d.main scratch s agree size scanned
  unfold mainUsing
  rw [Walk.result_eq trace (fun _ other => Walk.Returned.unique other trace)]
  cases ans : ReleaseReplay.range d none e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s with
  | none => rw [ans] at obs; simp [DequeControl.complete_eq,obs]
  | some u => rw [ans] at obs; simp [DequeControl.complete_eq,obs.1,obs.2]

theorem main_eq (scratch : Scratch) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : σ) (size : d.main.length ≤ 4000000)
    (scanned : ReleaseControl.scanBytes d none d.main.length ⟨0,0⟩ d.main = .complete) :
    main scratch e call d s = ReleaseReplay.range d none e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s := by
  simp only [main,Walk.definition_eq,Bool.false_eq_true,if_false,ReleaseExecHeader.step,
    mainUsing_eq scratch e call d s (ExecRange.standard _ _ _ _ _ _) size scanned]
  rfl

end RegScript.CSource.DeclaredWalk
