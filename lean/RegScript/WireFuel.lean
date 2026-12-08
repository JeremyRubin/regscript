import RegScript.Wire

namespace RegScript.Wire

private def within (bound : Nat) : Frame → Prop
  | .success => True
  | .op _ rest => rest.length ≤ bound
  | .loop _ body rest => body.length ≤ bound ∧ rest.length ≤ bound
  | .branch _ _ yes no rest =>
    yes.length ≤ bound ∧ no.length ≤ bound ∧ rest.length ≤ bound

private theorem span_bound (n : Nat) (bytes field rest : Bytes)
    (h : span n bytes = some (field, rest)) :
    field.length ≤ bytes.length ∧ rest.length ≤ bytes.length := by
  simp [span] at h
  grind

private theorem compact_bound (bytes : Bytes) (n : Nat) (rest : Bytes)
    (h : VM.readCompact bytes = some (n, rest)) : rest.length ≤ bytes.length := by
  cases bytes with
  | nil => simp [VM.readCompact] at h
  | cons tag tail =>
    simp [VM.readCompact, guard, failure, Alternative.failure] at h
    split at h <;> simp_all <;> grind

private theorem fixed_bound (n : Nat) (bytes : Bytes) (f : Frame)
    (h : fixed n bytes = some f) : within bytes.length f := by
  simp [fixed, Option.bind_eq_some_iff] at h
  rcases h with ⟨field, rest, hs, rfl⟩
  exact (span_bound _ _ _ _ hs).2

private theorem vector_bound (n : Nat) (bytes : Bytes) (f : Frame)
    (h : vector n bytes = some f) : within bytes.length f := by
  unfold vector at h
  split at h <;> first | exact fixed_bound _ _ _ h | contradiction

private theorem policy_bound (header : UInt8) (bytes : Bytes) (f : Frame)
    (h : policyFrame header bytes = some f) : within bytes.length f := by
  cases bytes with
  | nil => simp [policyFrame] at h
  | cons kind args =>
    simp only [policyFrame] at h
    split at h
    next => cases h; trivial
    next =>
      split at h
      next => cases h; trivial
      next =>
        split at h <;> first | exact fixed_bound _ _ _ h | skip
        · simp [Option.bind_eq_some_iff] at h
          grind [→ fixed_bound]
        · cases args with
          | nil => contradiction
          | cons cond sizes =>
            simp [Option.bind_eq_some_iff] at h
            grind [within, → compact_bound, → span_bound]
        · cases args with
          | nil => contradiction
          | cons width desc =>
            dsimp only at h
            split at h
            · exact fixed_bound _ _ _ h
            · simp [Option.bind_eq_some_iff] at h
              grind [within, → fixed_bound]

private theorem frame_bound (header : UInt8) (bytes : Bytes) (f : Frame)
    (h : frame header bytes = some f) : within bytes.length f := by
  simp only [frame] at h
  split at h <;> first
    | exact fixed_bound _ _ _ h
    | exact vector_bound _ _ _ h
    | exact policy_bound _ _ _ h
    | contradiction
    | solve | cases h; trivial
    | skip
  · split at h
    · cases h; trivial
    · split at h
      · simp [Option.bind_eq_some_iff] at h
        grind [within, → span_bound]
      · contradiction
  · split at h
    · cases h; trivial
    · split at h
      · split at h
        · exact fixed_bound _ _ _ h
        · split at h
          · exact fixed_bound _ _ _ h
          · contradiction
      · contradiction

/-- Any fuel at least as large as the enclosing byte range gives the same
answer. Malformed, upgrade, and decoded outcomes are all covered. -/
theorem scanRange_fuel_irrelevant (a b offset ifDepth loopDepth : Nat)
    (wire : Bytes) (rev : List Instr) (ha : wire.length ≤ a) (hb : wire.length ≤ b) :
    scanRange a offset ifDepth loopDepth wire rev =
      scanRange b offset ifDepth loopDepth wire rev := by
  induction a generalizing b offset ifDepth loopDepth wire rev with
  | zero =>
    have h : wire = [] := List.length_eq_zero_iff.mp (by omega)
    subst wire
    cases b <;> rfl
  | succ a ih =>
    cases wire with
    | nil => cases b <;> rfl
    | cons header tail =>
      cases b with
      | zero => simp at hb
      | succ b =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at ha hb
        simp only [scanRange]
        cases h : frame header tail with
        | none => rfl
        | some f =>
          have bounds := frame_bound _ _ _ h
          cases f with
          | success => rfl
          | op args rest => exact ih _ _ _ _ rest _ (Nat.le_trans bounds ha) (Nat.le_trans bounds hb)
          | loop count body rest =>
            simp only [within] at bounds
            simp only [ih b _ _ _ body [] (Nat.le_trans bounds.1 ha) (Nat.le_trans bounds.1 hb)]
            split <;> first | rfl | skip
            split <;> first | rfl | exact ih _ _ _ _ rest _ (Nat.le_trans bounds.2 ha) (Nat.le_trans bounds.2 hb)
          | branch cond len yes no rest =>
            simp only [within] at bounds
            simp only [ih b _ _ _ yes [] (Nat.le_trans bounds.1 ha) (Nat.le_trans bounds.1 hb),
              ih b _ _ _ no [] (Nat.le_trans bounds.2.1 ha) (Nat.le_trans bounds.2.1 hb)]
            split <;> first | rfl | skip
            split <;> first | rfl | skip
            split <;> first | rfl | exact ih _ _ _ _ rest _ (Nat.le_trans bounds.2.2 ha) (Nat.le_trans bounds.2.2 hb)

end RegScript.Wire
