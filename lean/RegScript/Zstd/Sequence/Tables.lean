import RegScript.ZstdFseState
import RegScript.ZstdSequences

/-! Invariants for the three FSE tables between blocks. A default table
can use fewer symbols than the alphabet, notably 29 offsets out of 32. -/
namespace RegScript.Zstd

def Tables.Valid (t : Tables) : Prop :=
  t.ll.toTable.Valid 36 9 ∧ t.of.toTable.Valid 32 8 ∧ t.ml.toTable.Valid 53 9

def SeqState.Valid (s : SeqState) : Prop :=
  ∀ t, s.tables = some t → t.Valid

theorem initial_valid : initialSeq.Valid := by simp [SeqState.Valid, initialSeq]

namespace Sequence

private theorem built {log : Nat} {freq : List Int} {t : SeqTable}
    (ok : seqBuild log freq = some t) : t.toTable.Valid freq.length log := by
  simp only [seqBuild, buildChecked, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at ok
  obtain ⟨⟨table,h⟩,_,rfl⟩ := ok
  exact buildFse_valid h

private theorem custom {read : ReadBits} {input rest : ByteArray} {log alphabet : Nat} {t : SeqTable}
    (ok : seqCustom read input log alphabet = some (t, rest)) :
    t.toTable.Valid alphabet log := by
  simp only [seqCustom, customChecked, bind, pure, Option.bind_eq_some_iff,
    Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨⟨⟨table,tail⟩,h⟩,_,rfl,rfl⟩ := ok
  exact readFse_valid h

theorem table_valid {read : ReadBits} {input rest : ByteArray} {mode alphabet log base : Nat}
    {freq : List Int} {prior : Option SeqTable} {t : SeqTable}
    (symbols : freq.length ≤ alphabet) (size : base ≤ log)
    (reuse : ∀ p, prior = some p → p.toTable.Valid alphabet log)
    (ok : seqTable seqOps read input mode alphabet log base freq prior = some (t,rest)) :
    t.toTable.Valid alphabet log := by
  unfold seqTable at ok
  split at ok
  · simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨table, builtOk, rfl, rfl⟩ := ok
    obtain ⟨l,n,entries⟩ := built builtOk
    refine ⟨Nat.le_trans l size, n, ?_⟩
    intro e he
    obtain ⟨symbol,bits,next⟩ := entries e he
    exact ⟨Nat.lt_of_lt_of_le symbol symbols,bits,next⟩
  · simp [guard, Option.bind_eq_some_iff] at ok
    obtain ⟨sym,_,small,rfl,rfl⟩ := ok
    simp [rleTable, Table.Valid, Entry.Valid, small]
  · exact custom ok
  · simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨old,found,rfl,rfl⟩ := ok
    exact reuse old found
  · contradiction

end Sequence
end RegScript.Zstd
