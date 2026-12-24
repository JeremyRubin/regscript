import WalkExecAllSteps

/-! The compact field and its entire payload lie in the selected
  frame. The same reader may stop at the operand boundary or see the
  next instruction. The cell size check belongs to execution. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Wire

private theorem compactIsolated {tag : UInt8} {tail xs rest : Bytes}
    (parsed : VM.readCompact (tag::(tail ++ rest)) = some (xs.length,xs ++ rest))
    (len : (tag::tail).length = compactWidth xs.length + xs.length) :
    VM.readCompact (tag::tail) = some (xs.length,xs) := by
  have width := (CPolicyFrame.prefix_width _ _ _ _ parsed).1
  have room : (CPolicyFrame.fieldWidth tag).toNat ≤ tail.length := by
    rw [List.length_cons] at len
    omega
  rw [CPolicyFrame.compact_eq] at parsed ⊢
  simp [CPolicyFrame.parseCompact, room, guard, List.take_append_of_le_length room,
    List.drop_append_of_le_length room, Nat.le_add_right_of_le room, failure,
    Alternative.failure] at parsed ⊢
  split at parsed <;> split at parsed <;> simp_all

theorem literalParsed {args rest : Bytes}
    (frame : ReleaseConstantFields.frame (args ++ rest) = some (.op args rest))
    (plain : args.head? ≠ some 255) :
    ∃ xs, VM.readCompact args = some (xs.length,xs) ∧
      VM.readCompact (args ++ rest) = some (xs.length,xs ++ rest) ∧
      args.length = compactWidth xs.length + xs.length := by
  cases args with
  | nil =>
    rcases ReleaseConstantFields.scanned frame with bad | ⟨_, _, eq, _, shape⟩
    · contradiction
    cases eq
    cases shape
  | cons tag tail =>
    have notEscape : tag ≠ 255 := by simpa using plain
    rw [List.cons_append, ReleaseConstantFields.frame, if_neg notEscape] at frame
    simp only [bind, Option.bind_eq_some_iff, Prod.exists, fixed, span] at frame
    obtain ⟨n, afterSize, parsed, _, _, splitAt, eq⟩ := frame
    cases eq
    split at splitAt
    next width =>
      have size : (tag::tail).length = compactWidth n + n := by
        rw [(Prod.mk.inj (Option.some.inj splitAt)).1] at width
        exact width
      obtain ⟨pre, header, wire⟩ := compact_prefix _ _ _ parsed
      have len := congrArg List.length wire
      simp only [List.length_append, List.length_cons] at size len
      have eq : afterSize.drop n = rest := by
        have suffix := (Prod.mk.inj (Option.some.inj splitAt)).2
        rw [wire, ← header, ← List.drop_drop, List.drop_left] at suffix
        exact suffix
      let xs := afterSize.take n
      have count : xs.length = n := by unfold xs; rw [List.length_take]; omega
      have parsed' : VM.readCompact (tag::(tail ++ rest)) = some (xs.length,xs ++ rest) := by
        rw [count, parsed, ← eq, List.take_append_drop]
      rw [← count] at size
      exact ⟨xs, compactIsolated parsed' size, parsed', size⟩
    contradiction

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
