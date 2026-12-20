import RegScript.Zstd.Sequence.Loop
import RegScript.ZstdNativeBlock
import Lean.Util.CollectAxioms

namespace RegScript.Zstd.Sequence

private theorem block {pages input out limit made} {c : Cursor} {b : Decoded}
    (valid : c.state.Valid)
    (ok : Native.step pages input c out limit = some (b,made)) :
    b.next.state.Valid := by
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
      exact valid
    · obtain ⟨rfl,rfl⟩ := branch
      exact valid

/-- Include every block the native loop can enter. The first block has
no previous tables. Only a complete nonterminal block can pass them on. -/
inductive BlockStart (pages : Placement) (input : ByteArray) : Cursor → Prop where
  | first {c : Cursor} (empty : c.state.tables = none) : BlockStart pages input c
  | after {c out limit b made} (prior : BlockStart pages input c)
      (done : Native.step pages input c out limit = some (b,made)) (more : b.last = false) :
      BlockStart pages input b.next

theorem BlockStart.valid {pages input c} (start : BlockStart pages input c) : c.state.Valid := by
  induction start with
  | first empty => simp [SeqState.Valid, empty]
  | after _ done _ prior => exact block prior done

/-- All seven table lookups have backing entries at the beginning of
an iteration. No success hypothesis on this iteration or later output. -/
theorem lookups {pages input c tail lit limit stream n s}
    (start : BlockStart pages input c)
    (header : nativeHeader tail lit limit c.state = some (some stream))
    (visit : Visit stream (n+1) s) :
    let t := stream.tables
    t.ll.entries.size ≤ 512 ∧ t.of.entries.size ≤ 256 ∧ t.ml.entries.size ≤ 512 ∧
    ∃ l o m, t.ll.entries[s.ll]? = some l ∧ t.of.entries[s.of]? = some o ∧
      t.ml.entries[s.ml]? = some m ∧ stored l = l ∧ stored o = o ∧ stored m = m ∧
      l.symbol < llBits.length ∧ l.symbol < llBase.length ∧
      m.symbol < mlBits.length ∧ m.symbol < mlBase.length ∧ o.symbol < 32 := by
  obtain ⟨valid,indices⟩ := visit.valid start.valid header
  obtain ⟨l,o,m⟩ := storage valid
  exact ⟨l,o,m,access valid indices⟩

open Lean in
run_cmd do
  for name in [``table_valid, ``header_valid, ``step, ``section_valid, ``lookups, ``sequence_casts] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end RegScript.Zstd.Sequence
