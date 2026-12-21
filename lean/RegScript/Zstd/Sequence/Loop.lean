import RegScript.Zstd.Sequence.Step
import RegScript.Zstd.Resolve

namespace RegScript.Zstd.Sequence

/-- A sequence is entered only after the preceding command was read.
Use equality to pass the actual history to each call. Table safety also
holds for the unrestricted relation, with arbitrary histories and
budgets at each step. A copy failure can only shorten these prefixes. -/
inductive Visit (stream : SeqStream) (link : Recent → Recent → Prop) (initial : Recent) :
    Nat → States → Recent → Prop where
  | first : Visit stream link initial stream.count stream.states initial
  | advance {n s left lit room previous recent cmd}
      (prior : Visit stream link initial (n+1) s previous)
      (carry : link previous recent)
      (read : nativeStep stream.input stream.tables s left lit room recent n = some cmd) :
      Visit stream link initial n cmd.states cmd.recent

theorem Visit.valid {input lit limit prior stream link initial n s recent}
    (start : SeqState.Valid prior)
    (header : nativeHeader input lit limit prior = some (some stream))
    (v : Visit stream link initial n s recent) : stream.tables.Valid ∧ s.InRange stream.tables := by
  rw [nativeHeader_eq] at header
  induction v with
  | first => exact header_valid start header
  | advance _ _ read ih =>
    rw [nativeStep_eq] at read
    exact ⟨ih.1, step ih.1 ih.2 read⟩

theorem Visit.history {stream initial n s recent} (v : Visit stream Eq initial n s recent)
    (valid : Resolve.Valid initial) : Resolve.Valid recent := by
  induction v with
  | first => exact valid
  | advance _ carry read ih => exact (Resolve.step (carry ▸ ih) read).1

private theorem retained {input t s left lit room recent acc n steps state}
    (ok : seqLoop seqOps wordRead input t s left lit room recent acc n = some (steps,state)) :
    state.tables = some t ∧ (Resolve.Valid recent → Resolve.Valid state.recent) := by
  induction n generalizing s left lit room recent acc with
  | zero =>
    simp [seqLoop, guard, Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact ⟨rfl,id⟩
  | succ n ih =>
    simp only [seqLoop, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨cmd,read,rest⟩ := ok
    rw [← nativeStep_eq] at read
    obtain ⟨tables,history⟩ := ih rest
    exact ⟨tables,fun valid => history (Resolve.step valid read).1⟩

/-- Empty sections preserve both tables and history. Zero-bit commands
can still change the history, including the one passed to the next block. -/
theorem section_valid {input lit limit prior steps state} (valid : SeqState.Valid prior)
    (ok : readSequences wordRead input lit limit prior = some (steps,state)) :
    state.Valid ∧ (Resolve.Valid prior.recent → Resolve.Valid state.recent) := by
  simp only [readSequences, readSequencesWith, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_ | stream,header,loop⟩ := ok
  · cases loop
    exact ⟨valid,id⟩
  · obtain ⟨same,history⟩ := retained loop
    refine ⟨?_,history⟩
    intro t ht
    rw [same] at ht
    cases ht
    exact (header_valid valid header).1

end RegScript.Zstd.Sequence
