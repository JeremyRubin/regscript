import RegScript.Zstd.Sequence.Step
import RegScript.ZstdNativeSequences

namespace RegScript.Zstd.Sequence

/-- A sequence is entered only after the preceding command was read.
Allow any output and literal budgets, so an early copy failure can only
shorten the prefixes covered here. -/
inductive Visit (stream : SeqStream) : Nat → States → Prop where
  | first : Visit stream stream.count stream.states
  | advance {n s left lit room recent cmd}
      (prior : Visit stream (n+1) s)
      (read : nativeStep stream.input stream.tables s left lit room recent n = some cmd) :
      Visit stream n cmd.states

theorem Visit.valid {input lit limit prior stream n s}
    (start : SeqState.Valid prior)
    (header : nativeHeader input lit limit prior = some (some stream))
    (v : Visit stream n s) : stream.tables.Valid ∧ s.InRange stream.tables := by
  rw [nativeHeader_eq] at header
  induction v with
  | first => exact header_valid start header
  | advance _ read ih =>
    rw [nativeStep_eq] at read
    exact ⟨ih.1, step ih.1 ih.2 read⟩

private theorem retained {input t s left lit room recent acc n steps state}
    (ok : seqLoop seqOps wordRead input t s left lit room recent acc n = some (steps,state)) :
    state.tables = some t := by
  induction n generalizing s left lit room recent acc with
  | zero =>
    simp [seqLoop, guard, Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl
  | succ n ih =>
    simp only [seqLoop, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨cmd,_,rest⟩ := ok
    exact ih rest

/-- A section with no sequences preserves its predecessor's tables.
A nonempty one keeps the newly installed tables, even for zero-bit
runs in which no input bit is consumed by a transition. -/
theorem section_valid {input lit limit prior steps state} (valid : SeqState.Valid prior)
    (ok : readSequences wordRead input lit limit prior = some (steps,state)) :
    state.Valid := by
  simp only [readSequences, readSequencesWith, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_ | stream,header,loop⟩ := ok
  · cases loop
    exact valid
  · intro t ht
    have same := retained loop
    rw [same] at ht
    cases ht
    exact (header_valid valid header).1

end RegScript.Zstd.Sequence
