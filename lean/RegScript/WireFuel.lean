import RegScript.Wire

namespace RegScript.Wire

/-- Bytes still to be scanned after consuming this header and its operands. -/
def Frame.pendingBytes : Frame → Nat
  | .success => 0
  | .op _ rest => rest.length
  | .loop _ body rest => body.length + rest.length
  | .branch _ _ yes no rest => yes.length + no.length + rest.length

private abbrev within (bound : Nat) (f : Frame) := f.pendingBytes ≤ bound

private theorem span_bound (n : Nat) (bytes field rest : Bytes)
    (h : span n bytes = some (field, rest)) :
    field.length + rest.length = bytes.length := by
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
  have := span_bound _ _ _ _ hs
  change _ ≤ bytes.length
  simp only [Frame.pendingBytes]
  omega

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
    next => cases h; exact Nat.zero_le _
    next =>
      split at h
      next => cases h; exact Nat.zero_le _
      next =>
        split at h <;> first | exact fixed_bound _ _ _ h | skip
        · simp [Option.bind_eq_some_iff] at h
          grind [→ fixed_bound]
        · cases args with
          | nil => contradiction
          | cons cond sizes =>
            simp [Option.bind_eq_some_iff] at h
            grind [Frame.pendingBytes, → compact_bound, → span_bound]
        · cases args with
          | nil => contradiction
          | cons width desc =>
            dsimp only at h
            split at h
            · exact fixed_bound _ _ _ h
            · simp [Option.bind_eq_some_iff] at h
              grind [Frame.pendingBytes, → fixed_bound]

theorem frame_pendingBytes_le (header : UInt8) (bytes : Bytes) (f : Frame)
    (h : frame header bytes = some f) : f.pendingBytes ≤ bytes.length := by
  simp only [frame] at h
  split at h <;> first
    | exact fixed_bound _ _ _ h
    | exact vector_bound _ _ _ h
    | exact policy_bound _ _ _ h
    | contradiction
    | solve | cases h; exact Nat.zero_le _
    | skip
  · split at h
    · cases h; exact Nat.zero_le _
    · split at h
      · simp [Option.bind_eq_some_iff] at h
        grind [Frame.pendingBytes, → span_bound]
      · contradiction
  · split at h
    · cases h; exact Nat.zero_le _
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
          have bounds := frame_pendingBytes_le _ _ _ h
          cases f with
          | success => rfl
          | op args rest => exact ih _ _ _ _ rest _ (Nat.le_trans bounds ha) (Nat.le_trans bounds hb)
          | loop count body rest =>
            simp only [Frame.pendingBytes] at bounds
            simp only [ih b _ _ _ body [] (by omega) (by omega)]
            split <;> first | rfl | skip
            split <;> first | rfl | exact ih _ _ _ _ rest _ (by omega) (by omega)
          | branch cond len yes no rest =>
            simp only [Frame.pendingBytes] at bounds
            simp only [ih b _ _ _ yes [] (by omega) (by omega),
              ih b _ _ _ no [] (by omega) (by omega)]
            split <;> first | rfl | skip
            split <;> first | rfl | skip
            split <;> first | rfl | exact ih _ _ _ _ rest _ (by omega) (by omega)

end RegScript.Wire
