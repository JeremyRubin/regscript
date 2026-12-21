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

/-- Write the fields of Z16Entry and read them back as natural numbers. -/
def stored (e : Entry) : Entry :=
  ⟨e.base.toUInt16.toNat, e.symbol.toUInt8.toNat, e.bits.toUInt8.toNat⟩

private theorem exact_entry {e : Entry} {alphabet log : Nat}
    (valid : e.Valid log alphabet) (small : log ≤ 9) (symbols : alphabet ≤ 256) : stored e = e := by
  obtain ⟨sym,bits,range⟩ := valid
  have capacity : 2^log ≤ 512 := Nat.pow_le_pow_right (by decide) small
  have bound := Nat.le_trans (Nat.le_add_right e.base _) (Nat.le_trans range capacity)
  have base : e.base.toUInt16.toNat = e.base := UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)
  have symbol : e.symbol.toUInt8.toNat = e.symbol := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  have width : e.bits.toUInt8.toNat = e.bits := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  rw [stored,base,symbol,width]

/-- No assumption on the bitstream or the result of this sequence.
In C the initial three loads precede the guard on the offset symbol. -/
theorem access {t : Tables} {s : States} (valid : t.Valid) (indices : s.InRange t) :
    ∃ l o m, t.ll.entries[s.ll]? = some l ∧ t.of.entries[s.of]? = some o ∧
      t.ml.entries[s.ml]? = some m ∧ stored l = l ∧ stored o = o ∧ stored m = m ∧
      l.symbol < Native.llBits.length ∧ l.symbol < Native.llBase.length ∧
      m.symbol < Native.mlBits.length ∧ m.symbol < Native.mlBase.length ∧ o.symbol < 32 := by
  obtain ⟨l,hl,a⟩ := valid.1.start indices.1
  obtain ⟨o,ho,b⟩ := valid.2.1.start indices.2.1
  obtain ⟨m,hm,c⟩ := valid.2.2.start indices.2.2
  exact ⟨l,o,m,hl,ho,hm,exact_entry a t.ll.logBound (by decide),
    exact_entry b t.of.logBound (by decide), exact_entry c t.ml.logBound (by decide),
    a.1,a.1,c.1,c.1,b.1⟩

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
