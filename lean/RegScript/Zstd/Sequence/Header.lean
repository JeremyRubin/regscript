import RegScript.Zstd.Sequence.Tables

namespace RegScript.Zstd

def States.InRange (s : States) (t : Tables) : Prop :=
  s.ll < 2^t.ll.log ∧ s.of < 2^t.of.log ∧ s.ml < 2^t.ml.log

namespace Sequence

theorem fields {input : ByteArray} {left a b c x y z rest : Nat}
    (ok : seqOps.fields wordRead input left a b c = some (x,y,z,rest)) :
    x < 2^a ∧ y < 2^b ∧ z < 2^c := by
  change three wordRead _ _ _ _ _ = _ at ok
  rw [wordRead_eq] at ok
  simp [three, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_,rfl,rfl,rfl,rfl⟩ := ok
  exact ⟨bitRead_bound ..,bitRead_bound ..,bitRead_bound ..⟩

/-- A populated section installs all three tables before extracting
the initial states in LL, OF, ML order. Even a subsequent failure
cannot use an uninitialized slot for the first sequence. -/
theorem header_valid {input : ByteArray} {litCount limit : Nat} {prior : SeqState} {s : SeqStream}
    (valid : prior.Valid)
    (ok : seqHeader seqOps wordRead input litCount limit prior = some (some s)) :
    s.tables.Valid ∧ s.states.InRange s.tables := by
  simp only [seqHeader, bind, pure, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,head,_,ok⟩ := ok
  split at ok
  · simp [Option.bind_eq_some_iff] at ok
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨⟨count,pos⟩,_,_,_,mode,_,_,_,⟨ll,t1⟩,hl,⟨off,t2⟩,ho,
    ⟨ml,tail⟩,hm,_,_,⟨l,o,m,left⟩,hf,h⟩ := ok
  cases h
  refine ⟨⟨table_valid (by decide) (by decide) ?_ hl, table_valid (by decide) (by decide) ?_ ho,
    table_valid (by decide) (by decide) ?_ hm⟩, fields hf⟩
  · intro t h
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (valid p hp).1
  · intro t h
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (valid p hp).2.1
  · intro t h
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (valid p hp).2.2

end Sequence
end RegScript.Zstd
