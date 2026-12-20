import RegScript.CSource.Walk.RoutineCode
import RegScript.CSourceScanStack

namespace RegScript.CSource.RoutineScan
open RoutineDepth (Frames repeatLimit conditionalLimit)

def zero : Frames := ⟨selected.initial,selected.initial⟩

def observe (s : Step.State μ) : Frames :=
  ⟨s.loops.toNat,(selected.conditionals s.depth s.loops).toNat⟩

def record (peak current : Frames) : Frames :=
  ⟨selected.repeats peak.loops current.loops, selected.branches peak.branches current.branches⟩

/-- At a represented state the subtraction is exact even before
taking maxima. No wrap can turn a live conditional into a large count. -/
theorem observe_eq {s : Step.State μ} {state : Native.Scan.State} (rep : ScanStack.Rep s state) :
    s.loops ≤ s.depth ∧ observe s = ⟨Native.Scan.loops state.frames, Native.Scan.ifs state.frames⟩ := by
  have counts := Native.Scan.count_depth state.frames
  have le : s.loops ≤ s.depth := by rw [UInt32.le_iff_toNat_le, rep.loops, rep.depth]; omega
  refine ⟨le,?_⟩
  unfold observe
  rw [selected_eq, conditionals_eq, UInt32.toNat_sub_of_le _ _ le, rep.loops, rep.depth, ← counts, Nat.add_sub_cancel]

theorem fold_eq (visits : List Frames) (peak : Frames) :
    visits.foldl record peak = RoutineDepth.bounds visits peak := by
  induction visits generalizing peak with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, RoutineDepth.bounds, record, selected_eq, repeat_eq, branch_eq]

/-- Use the two imported stores and the imported call guard on the
same trace. Each caller frame remains live throughout the callee. -/
theorem guard_iff (caller : Frames) (visits : List Frames)
    (hl : caller.loops ≤ repeatLimit) (hi : caller.branches ≤ conditionalLimit) :
    RoutineCall.allows (visits.foldl record zero) caller.loops caller.branches = true ↔
      ∀ v ∈ visits, caller.loops + v.loops ≤ repeatLimit ∧
        caller.branches + v.branches ≤ conditionalLimit := by
  rw [fold_eq, zero, selected_eq, initial_eq, RoutineCall.allows_eq]
  exact RoutineDepth.guard_iff caller visits hl hi

end RegScript.CSource.RoutineScan
