import RegScript.Zstd.Sequence.Loop
import RegScript.ZstdNativeBlock
import Lean.Util.CollectAxioms

namespace RegScript.Zstd.Sequence

private theorem block {pages input out limit made} {c : Cursor} {b : Decoded}
    (valid : c.state.Valid)
    (ok : Native.step pages input c out limit = some (b,made)) :
    b.next.state.Valid ∧ (Resolve.Valid c.state.recent → Resolve.Valid b.next.state.recent) := by
  simp only [Native.step, Native.ownerCopy_eq, bind, pure, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨last,kind,size,start⟩,_,data,_,branch⟩ := ok
  split at branch
  · simp only [Option.bind_eq_some_iff] at branch
    obtain ⟨⟨lit,tree,tail⟩,_,⟨steps,state,out⟩,seqs,result⟩ := branch
    cases result
    rw [nativeSequences_eq] at seqs
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at seqs
    obtain ⟨⟨_,_⟩,parsed,_,_,rfl,rfl,rfl⟩ := seqs
    exact section_valid valid parsed
  · simp only [Option.bind_eq_some_iff] at branch
    obtain ⟨_,_,branch⟩ := branch
    split at branch <;> simp [Option.bind_eq_some_iff] at branch
    · obtain ⟨_,_,rfl,rfl⟩ := branch
      exact ⟨valid,id⟩
    · obtain ⟨rfl,rfl⟩ := branch
      exact ⟨valid,id⟩

/-- Include every block the native loop can enter. The first block has
no previous tables. Only a complete nonterminal block can pass them on. -/
inductive BlockStart (pages : Placement) (input : ByteArray) : Cursor → Cursor → Prop where
  | first {c : Cursor} (empty : c.state.tables = none) : BlockStart pages input c c
  | after {origin c out limit b made} (prior : BlockStart pages input origin c)
      (done : Native.step pages input c out limit = some (b,made)) (more : b.last = false) :
      BlockStart pages input origin b.next

theorem BlockStart.valid {pages input origin c} (start : BlockStart pages input origin c) :
    c.state.Valid ∧ (Resolve.Valid origin.state.recent → Resolve.Valid c.state.recent) := by
  induction start with
  | first empty => simp [SeqState.Valid, empty]
  | after _ done _ prior =>
    obtain ⟨tables,history⟩ := block prior.1 done
    exact ⟨tables,history ∘ prior.2⟩

/-- All seven table lookups have backing entries at the beginning of
an iteration. No success hypothesis on this iteration or later output. -/
theorem lookups {pages input origin c tail lit limit stream link initial n s recent}
    (start : BlockStart pages input origin c)
    (header : nativeHeader tail lit limit c.state = some (some stream))
    (visit : Visit stream link initial (n+1) s recent) :
    let t := stream.tables
    t.ll.entries.size ≤ 512 ∧ t.of.entries.size ≤ 256 ∧ t.ml.entries.size ≤ 512 ∧
    ∃ l o m, t.ll.entries[s.ll]? = some l ∧ t.of.entries[s.of]? = some o ∧
      t.ml.entries[s.ml]? = some m ∧ stored l = l ∧ stored o = o ∧ stored m = m ∧
      l.symbol < Native.llBits.length ∧ l.symbol < Native.llBase.length ∧
      m.symbol < Native.mlBits.length ∧ m.symbol < Native.mlBase.length ∧ o.symbol < 32 := by
  obtain ⟨valid,indices⟩ := visit.valid start.valid.1 header
  obtain ⟨l,o,m⟩ := storage valid
  exact ⟨l,o,m,access valid indices⟩

/-- Start with the decoder's initial distances and pass each returned
history to the next command. This holds for any stream and budgets,
including a prefix that ends with a rejected command or copy. -/
theorem offsets {pages input c stream n s recent}
    (start : BlockStart pages input ⟨0,none,initialSeq⟩ c)
    (visit : Visit stream Eq c.state.recent (n+1) s recent) :
    Resolve.Valid recent ∧
    ∀ {left lit room cmd},
      nativeStep stream.input stream.tables s left lit room recent n = some cmd →
      ∃ o, stream.tables.of.entries[s.of]? = some o ∧
        Resolve.run (2^o.symbol + bitRead stream.input (left - o.symbol) o.symbol)
          (cmd.step.literals == 0) recent Resolve.imported.program =
            some (cmd.step.distance,cmd.recent) := by
  have valid := visit.history (start.valid.2 Resolve.initial)
  exact ⟨valid,fun read => (Resolve.step valid read).2⟩

/-- Replace the offset operation with the recovered helper at any
reachable command. This includes failures before the call and the
zero-distance rejection after the helper writes the history. -/
theorem command {pages input c stream n s recent}
    (start : BlockStart pages input ⟨0,none,initialSeq⟩ c)
    (visit : Visit stream Eq c.state.recent (n+1) s recent)
    (left lit room : Nat) :
    nativeStepWith (fun v noLit => Resolve.run v.val noLit recent Resolve.imported.program)
        stream.input stream.tables s left lit room n =
      nativeStep stream.input stream.tables s left lit room recent n := by
  have valid := visit.history (start.valid.2 Resolve.initial)
  rw [nativeStep_eq]
  exact nativeStepWith_eq _ _ _ _ _ _ _ _ _
    (fun v noLit fits => Resolve.run_eq v noLit recent fits valid)

open Lean in
run_cmd do
  for name in [``table_valid, ``header_valid, ``step, ``section_valid, ``lookups, ``offsets,
      ``command, ``sequence_casts] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end RegScript.Zstd.Sequence
