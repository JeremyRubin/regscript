import RegScript.NativeWalkSimulation

namespace RegScript.Native.Execute.FrameEnd
open VM

/-- Active frame fields at their C widths. The caller has reached the end
of the current reader; continuation restores the parent or revisits a loop. -/
structure FrameWords where
  parentEnd : UInt32
  resume : UInt32
  outer : UInt8
  len : UInt8
  visits : UInt16

def FrameWords.view (f : FrameWords) : Saved :=
  ⟨f.parentEnd.toNat, f.resume.toNat, f.outer.toNat, f.len.toNat, f.visits.toNat⟩

@[export regscript_resume_again]
def again (visits : UInt16) : Bool := visits > 1

@[export regscript_resume_pc]
def nextPC (stop : UInt32) (len : UInt8) (visits : UInt16) : UInt32 :=
  if again visits then stop - len.toUInt32 else stop

@[export regscript_resume_limit]
def nextLimit (parent stop : UInt32) (visits : UInt16) : UInt32 :=
  if again visits then stop else parent

@[export regscript_resume_ordinal]
def machineOrdinal (visits : UInt16) (active outer : UInt8) : UInt8 :=
  if again visits then active + 1 else if visits == 1 then outer else active

/-- The remaining frames are untouched. The active ordinal array is listed
innermost first; popping a REPEAT exposes the existing enclosing slot. -/
def nextState (f : FrameWords) (rest : List Saved) (ids : Bytes) : State :=
  let nextIds := if again f.visits then
      machineOrdinal f.visits (ids.headD 0) f.outer :: ids.tail
    else if f.visits == 0 then ids else ids.tail
  let frames := if again f.visits then { f with visits := f.visits - 1 }.view :: rest else rest
  ⟨(nextPC f.resume f.len f.visits).toNat, (nextLimit f.parentEnd f.resume f.visits).toNat,
    frames, nextIds.map UInt8.toNat⟩

/-- A completed REPEAT restores its captured outer ordinal. On a nested
REPEAT, the frame and the already-live enclosing slot record the same byte. -/
theorem nextState_eq (f : FrameWords) (rest : List Saved) (ids : Bytes) (endPos : Nat)
    (fits : f.visits.toNat > 1 → f.len.toUInt32 ≤ f.resume)
    (outer : f.visits.toNat = 1 → ∀ x ∈ ids.tail.head?, x = f.outer) :
    nextState f rest ids = resume ⟨endPos, endPos, f.view :: rest, ids.map UInt8.toNat⟩ f.view rest := by
  cases hv : f.visits.toNat with
  | zero =>
    have h : f.visits = 0 := UInt16.toNat_inj.mp hv
    simp [nextState, nextPC, nextLimit, again, FrameWords.view, resume, h]
  | succ n =>
    cases n with
    | zero =>
      have h : f.visits = 1 := UInt16.toNat_inj.mp hv
      cases ids with
      | nil => simp [nextState, nextPC, nextLimit, again, FrameWords.view, resume, restore, h]
      | cons x xs =>
        cases xs with
        | nil => simp [nextState, nextPC, nextLimit, again, FrameWords.view, resume, restore, h]
        | cons y ys =>
          have same : y = f.outer := outer hv y (by simp)
          simp [nextState, nextPC, nextLimit, again, FrameWords.view, resume, restore, h, same]
    | succ n =>
      have live : again f.visits = true := by simp [again, UInt16.lt_iff_toNat_lt, hv]
      have len := fits (by omega)
      have v : (1 : UInt16) ≤ f.visits := by simp [UInt16.le_iff_toNat_le, hv]
      have rem := UInt16.toNat_sub_of_le f.visits 1 v
      cases ids <;> simp [nextState, nextPC, nextLimit, live, machineOrdinal,
        FrameWords.view, resume, hv, UInt32.toNat_sub_of_le _ _ len, rem, UInt8.toNat_add]

/-- A non-debug C call at an empty frame stack returns COMPLETE immediately. -/
theorem executionStep_done (ctx : Context) (wire : Bytes) (endPos : Nat) (ids : List Nat) (st : Machine) :
    executionStep ctx wire (⟨endPos, endPos, [], ids⟩, st) = some (.inl st) := by
  unfold executionStep
  change (if endPos = endPos then _ else _) = _
  rw [if_pos rfl]

/-- The exported execution-pass field calculations give one full transition
of the physical Lean walker, including saved-frame popping and loop revisits. -/
theorem executionStep_resume (ctx : Context) (wire : Bytes) (endPos : Nat) (st : Machine)
    (f : FrameWords) (rest : List Saved) (ids : Bytes)
    (fits : f.visits.toNat > 1 → f.len.toUInt32 ≤ f.resume)
    (outer : f.visits.toNat = 1 → ∀ x ∈ ids.tail.head?, x = f.outer) :
    executionStep ctx wire (⟨endPos, endPos, f.view :: rest, ids.map UInt8.toNat⟩, st) =
      some (.inr (nextState f rest ids, st)) := by
  rw [nextState_eq f rest ids endPos fits outer]
  unfold executionStep
  change (if endPos = endPos then _ else _) = _
  rw [if_pos rfl]

end RegScript.Native.Execute.FrameEnd
