import RegScript.CSourceFrontend

/-! The scanner records the greatest REPEAT and IF depth separately for a
routine. The call guard adds the caller's live frame counts; BATCH supplies
one extra repeat frame when it enters the callee. -/
namespace RegScript.RoutineDepth

def repeatLimit : Nat := cEnumValue! "MAX_REPEAT"
def conditionalLimit : Nat := cEnumValue! "MAX_IF"

structure Frames where
  loops : Nat
  branches : Nat
deriving DecidableEq, Repr

def bounds (visits : List Frames) (acc : Frames := ⟨0, 0⟩) : Frames :=
  match visits with
  | [] => acc
  | step :: tail => bounds tail ⟨max acc.loops step.loops, max acc.branches step.branches⟩

private theorem bounds_iff (visits : List Frames) (acc cap : Frames) :
    (bounds visits acc).loops ≤ cap.loops ∧ (bounds visits acc).branches ≤ cap.branches ↔
      acc.loops ≤ cap.loops ∧ acc.branches ≤ cap.branches ∧
      ∀ v ∈ visits, v.loops ≤ cap.loops ∧ v.branches ≤ cap.branches := by
  induction visits generalizing acc with
  | nil => simp [bounds]
  | cons head tail ih =>
    simp only [bounds, ih, Nat.max_le, List.mem_cons]
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩,rest⟩
      refine ⟨a, c, fun v hv => ?_⟩
      rcases hv with rfl | hv
      · exact ⟨b,d⟩
      · exact rest v hv
    · rintro ⟨a,c,h⟩
      have hh := h head (Or.inl rfl)
      exact ⟨⟨a, hh.1⟩, ⟨c, hh.2⟩, fun v mem => h v (Or.inr mem)⟩

/-- The guard is exact for the supplied scanner trace. Non-nested calls
cannot consume a frame beyond the physical arrays on any covered visit. -/
theorem guard_iff (caller : Frames) (visits : List Frames)
    (outerLoops : caller.loops ≤ repeatLimit) (outerBranches : caller.branches ≤ conditionalLimit) :
    (bounds visits).loops + caller.loops ≤ repeatLimit ∧
      (bounds visits).branches + caller.branches ≤ conditionalLimit ↔ ∀ v ∈ visits,
        caller.loops + v.loops ≤ repeatLimit ∧ caller.branches + v.branches ≤ conditionalLimit := by
  let cap : Frames := ⟨repeatLimit - caller.loops, conditionalLimit - caller.branches⟩
  have h := bounds_iff visits ⟨0,0⟩ cap
  simp [cap] at h
  rw [show (bounds visits).loops + caller.loops ≤ repeatLimit ↔
           (bounds visits).loops ≤ repeatLimit - caller.loops by omega,
      show (bounds visits).branches + caller.branches ≤ conditionalLimit ↔
           (bounds visits).branches ≤ conditionalLimit - caller.branches by omega, h]
  constructor <;> intro hall v mem <;> have := hall v mem <;> omega

end RegScript.RoutineDepth
