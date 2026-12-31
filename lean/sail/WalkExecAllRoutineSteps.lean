import WalkExecAllRoutineScope

/-! Close the routine rule by induction on the remaining call depth.
    Descendants inherit enclosing ordinals and IF frames. Siblings
    reuse the same call depth, with independent argument charges. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge Native.Execute

/-- The instruction rules at an admitted entry may use only the calls
    available one level below it. -/
def ChildSteps (svc : Link.Services) (e : Main) (lengths storage : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) :=
  ∀ {id first wire defn f fs frames callerRAM} {ids : List Nat},
    (e.dir.starts.2.zip e.dir.routines)[id]? = some (first,wire) →
    defs[id]? = some defn → routineUsing Extensions.reader e.dir (first,wire) = some defn →
    Batch.admitted fs.length e.dir.routines.length ⟨ids.length, ifs frames⟩ defn.peak →
    let child := e.child first f fs frames callerRAM
    RoutineBody svc child lengths storage (effects.callee id) defs (f::fs) →
    Steps svc (child.model (invariant child (Cells child lengths storage)) (effects.callee id) defs)

variable {svc : Link.Services} {lengths storage fee : Nat} {defs : List Routine}
  {e : Main} {effects : ReleaseControl.Effects State} {fs : List Suspended}

private theorem byDepth (n : Nat) (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (step : ChildSteps svc e lengths storage effects defs)
    (depth : e.dir.routines.length - fs.length ≤ n) :
    RoutineBody svc e lengths storage effects defs fs := by
  induction n generalizing e effects fs with
  | zero =>
    intro id first wire defn cursor callerRAM f frames ids st s a work calls row found built admitted
    have short := admitted.1
    omega
  | succ n ih =>
    intro id first wire defn cursor callerRAM f frames ids st s a work calls
      row found built admitted callers ready walk
    have smaller : e.dir.routines.length - (f::fs).length ≤ n := by
      have short := admitted.1
      rw [List.length_cons]
      omega
    have subs : RoutineBody svc (e.child first f fs frames callerRAM)
        lengths storage (effects.callee id) defs (f::fs) :=
      @ih (e.child first f fs frames callerRAM) (effects.callee id) (f::fs) parsed step smaller
    have rules := step (f := f) (frames := frames) (callerRAM := callerRAM) (ids := ids)
      row found built admitted subs
    exact Steps.routineScope rules parsed row built admitted callers ready walk

theorem ChildSteps.routines (step : ChildSteps svc e lengths storage effects defs)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee)) :
    RoutineBody svc e lengths storage effects defs fs :=
  byDepth _ parsed step (Nat.le_refl _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
