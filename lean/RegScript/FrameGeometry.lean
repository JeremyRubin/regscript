import RegScript.CHeader

namespace RegScript.Wire

/-- A framed header partitions exactly its original physical interval.
Control header widths count the opcode itself. -/
def Frame.partitions (tail : Bytes) : Frame → Prop
  | .success => True
  | .op args rest => tail = args ++ rest
  | .loop _ body rest => ∃ pre : Bytes, pre.length = 2 ∧ tail = pre ++ (body ++ rest)
  | .branch _ size yes no rest =>
    ∃ pre : Bytes, 1 + pre.length = size ∧ tail = pre ++ (yes ++ (no ++ rest))

private theorem split_span (n : Nat) (wire field suffix : Bytes) (h : span n wire = some (field, suffix)) :
    wire = field ++ suffix := by
  simp [span] at h
  rw [← h.2.1, ← h.2.2, List.take_append_drop]

private theorem fixed_partitions (n : Nat) (wire : Bytes) (f : Frame) (h : fixed n wire = some f) :
    f.partitions wire := by
  simp [fixed, Option.bind_eq_some_iff] at h
  obtain ⟨field, rest, hs, rfl⟩ := h
  exact split_span _ _ _ _ hs

private theorem compact_prefix (bytes rest : Bytes) (n : Nat) (h : VM.readCompact bytes = some (n, rest)) :
    ∃ pre : Bytes, pre.length = compactWidth n ∧ bytes = pre ++ rest := by
  cases bytes with
  | nil => contradiction
  | cons tag tail =>
    obtain ⟨width, rfl⟩ := CPolicyFrame.prefix_width tag tail rest n h
    have enough : (CPolicyFrame.fieldWidth tag).toNat ≤ tail.length := by
      rw [CPolicyFrame.compact_eq] at h
      by_cases fits : (CPolicyFrame.fieldWidth tag).toNat ≤ tail.length
      · exact fits
      simp [CPolicyFrame.parseCompact, fits, guard, failure] at h
    refine ⟨tag :: tail.take (CPolicyFrame.fieldWidth tag).toNat, ?_, by simp⟩
    simp [width, Nat.min_eq_left enough, Nat.add_comm]

private theorem policy_partitions (fmt : Nat) (kind : UInt8) (args : Bytes) (f : Frame)
    (h : CPolicyFrame.framed fmt kind args = some f) : f.partitions (kind :: args) := by
  unfold CPolicyFrame.framed at h
  split at h <;> first | exact fixed_partitions _ _ _ h | skip
  · simp [Option.bind_eq_some_iff] at h
    grind [→ fixed_partitions]
  · cases args with
    | nil => contradiction
    | cons cond lengths =>
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists] at h
      obtain ⟨t, afterT, ht, fLen, bodies, hf, yes, afterYes, hy, no, rest, hn, rfl⟩ := h
      obtain ⟨tp, tw, rfl⟩ := compact_prefix _ _ _ ht
      obtain ⟨fp, fw, rfl⟩ := compact_prefix _ _ _ hf
      refine ⟨kind :: cond :: tp ++ fp, ?_, ?_⟩
      · simp; omega
      · simp [split_span _ _ _ _ hy, split_span _ _ _ _ hn, List.append_assoc]
  · cases args with
    | nil => contradiction
    | cons width desc =>
      dsimp only at h
      split at h
      · exact fixed_partitions _ _ _ h
      · simp [Option.bind_eq_some_iff] at h
        grind [Frame.partitions, → fixed_partitions]
  · cases h; trivial

theorem frame_partitions (header : UInt8) (tail : Bytes) (f : Frame) (h : frame header tail = some f) :
    f.partitions tail := by
  rw [← CHeader.fromAction_eq] at h
  unfold CHeader.fromAction at h
  split at h <;> first | contradiction | exact fixed_partitions _ _ _ h | (cases h; trivial) | skip
  · split at h <;> try contradiction
    rename_i count size bytes _
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨body, rest, hs, rfl⟩ := h
    exact ⟨[count, size], rfl, by simp [split_span _ _ _ _ hs]⟩
  · split at h <;> first | exact policy_partitions _ _ _ _ h | contradiction

end RegScript.Wire
