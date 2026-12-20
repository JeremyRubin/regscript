import RegScript.Zstd.Sequence.Header

namespace RegScript.Zstd.Sequence

/-- The three initialized prefixes fit the declared arrays, including the
smaller offsets array. -/
theorem storage {t : Tables} (valid : t.Valid) :
    t.ll.entries.size ≤ 512 ∧ t.of.entries.size ≤ 256 ∧ t.ml.entries.size ≤ 512 := by
  obtain ⟨⟨l,ls,_⟩,⟨o,os,_⟩,⟨m,ms,_⟩⟩ := valid
  rw [ls,os,ms]
  exact ⟨Nat.pow_le_pow_right (by decide) l, Nat.pow_le_pow_right (by decide) o,
    Nat.pow_le_pow_right (by decide) m⟩

/-- No assumption on the bitstream or the result of this sequence.
In C the initial three loads precede the guard on the offset symbol. -/
theorem access {t : Tables} {s : States} (valid : t.Valid) (indices : s.InRange t) :
    ∃ l o m, t.ll.entries[s.ll]? = some l ∧ t.of.entries[s.of]? = some o ∧
      t.ml.entries[s.ml]? = some m ∧ l.symbol < llBits.length ∧ l.symbol < llBase.length ∧
      m.symbol < mlBits.length ∧ m.symbol < mlBase.length ∧ o.symbol < 32 := by
  obtain ⟨l,hl,a⟩ := valid.1.start indices.1
  obtain ⟨o,ho,b⟩ := valid.2.1.start indices.2.1
  obtain ⟨m,hm,c⟩ := valid.2.2.start indices.2.2
  exact ⟨l,o,m,hl,ho,hm,a.1,a.1,c.1,c.1,b.1⟩

private theorem next {t : SeqTable} {i n alphabet log : Nat} {e : Entry}
    (valid : t.toTable.Valid alphabet log) (hit : t.entries[i]? = some e)
    (fits : n < 2^e.bits) : e.base + n < 2^t.log := by
  have bound := (valid.2.2 e (Array.mem_of_getElem? hit)).2.2
  omega

/-- The transition consumes fields in LL, ML, OF order. The final
iteration leaves the three indices unchanged. -/
theorem step {input : ByteArray} {t : Tables} {s : States} {left lit room n : Nat} {r : Recent}
    {cmd : Command} (valid : t.Valid) (indices : s.InRange t)
    (ok : seqStep seqOps wordRead input t s left lit room r n = some cmd) :
    cmd.states.InRange t := by
  simp only [seqStep, bind, pure, Option.bind_eq_some_iff] at ok
  obtain ⟨l,hl,o,ho,m,hm,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tail⟩ := ok
  split at tail <;> simp only [Option.bind_some, Option.bind_eq_some_iff] at tail
  · obtain ⟨_,_,last⟩ := tail
    cases last
    exact indices
  · obtain ⟨⟨a,b,c,k⟩,bits,_,_,last⟩ := tail
    cases last
    obtain ⟨x,y,z⟩ := fields bits
    exact ⟨next valid.1 hl x, next valid.2.1 ho z, next valid.2.2 hm y⟩

end RegScript.Zstd.Sequence
