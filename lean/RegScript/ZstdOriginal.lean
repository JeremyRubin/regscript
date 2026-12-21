import RegScript.ZstdRetapeItem

/-! Recover the actual match lifetimes justified by a successful
scheduled presentation, before considering any replacement tape. -/
namespace RegScript.Zstd

private theorem original_checks {slot window input left fuel result}
    (ok : runBlocks executable (some slot) window input {} #[] left fuel = some result) :
    (Native.matchesOf result.trace).all (Native.accepts slot) := by
  have same := Native.run_again ok slot
  rw [ok] at same
  split at same
  · assumption
  · contradiction

theorem original {item physical program tape}
    (ok : ZstdTransport.spec item physical = some ⟨program, some tape⟩) :
    ∃ body result, taggedItem body = item ∧ decodeWith wire item physical = some result ∧
      result.output.toList = program ∧ 131072 < result.output.size ∧
      PageSchedule.Valid 64 ((result.output.size + 2047) / 2048) (Native.lastUse result.trace)
        (unpackChoices wordRead tape ((result.output.size + 2047) / 2048)) := by
  unfold ZstdTransport.spec ZstdTransport.usingReaders at ok
  split at ok <;> try contradiction
  rename_i rest shape
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨h,admitted,r,parsed,candidate⟩ := ok
  split at candidate <;> cases candidate
  rename_i nonempty
  have tagged : taggedItem (rest.map UInt8.toBitVec) = item := by
    apply ByteArray.ext
    simpa [taggedItem, Function.comp_def] using congrArg List.toArray shape.symm
  have decoded : decodeWith wire item physical = some r := by
    simp [decodeWith, shape, admitted, parsed]
  have large : 131072 < h.size :=
    Nat.lt_of_not_ge (mt (prefix_bounds admitted).2.2.2.2.2.1.mpr nonempty)
  rw [← executable_eq] at parsed
  have size := (payload_complete admitted parsed).1
  refine ⟨_, r, tagged, decoded, rfl, by omega, ?_⟩
  apply (Native.matches_iff decoded _).mp
  rw [payload, if_neg nonempty, if_neg (Nat.not_le_of_gt large)] at parsed
  exact original_checks parsed

end RegScript.Zstd
