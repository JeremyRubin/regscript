import Zstd.Sequence.Advanced

/-! A resident sequence changes the output and its position, the literal
    cursor, and a few low stack slots. The reverse bitstream, FSE tables,
    next indices and recent distances are all outside those writes. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {v u w t : Registers} {m z a : RAM}

namespace Block

/-- The four Huffman cursors and the current quota are local to
    literal copying. None of the sequence state depends on them. -/
structure RestartKept (v u : Registers) (before after : RAM) : Prop where
  stack : ∀ i, sp u+16 ≤ i → i < sp u+208 → (i < sp u+24 ∨ sp u+40 ≤ i) →
    (i < sp u+96 ∨ sp u+104 ≤ i) → (i < sp u+108 ∨ sp u+188 ≤ i) → after i = before i
  frame : ∀ i, u 10+12 ≤ i → i < u 10+36 → after i = before i
  work : ∀ i, v 10 ≤ i → i < v 10+5120 → after i = before i
  input : ∀ i, u 11 ≤ i → i < u 11+u 12 → after i = before i
  out : ∀ i, u 13 ≤ i → i < u 13+168 → (i < u 13+8 ∨ u 13+12 ≤ i) → after i = before i
  below : ∀ i, i < sp u → after i = before i

theorem RestartKept.state {input : ByteArray} {tables : ThreeTables} {ll off ml : Nat}
    (keep : RestartKept v u z a) (st : StateSlots u (v 10) z input tables ll off ml) :
    StateSlots u (v 10) a input tables ll off ml := by
  have row {i : Nat} {table : Zstd.Table} (old : Installed u (v 10) z i table) (ok : i < 3) :
      Installed u (v 10) a i table := by
    apply old.congr
    · intro p lo hi
      unfold tableLog at lo hi
      exact keep.frame p (by omega) (by omega)
    have offset := tableBounds ok
    have limit : 4 * 2^table.log ≤ Table.capacity i :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) old.limit)
    exact fun p lo hi => keep.work p (by omega) (by omega)
  have payload (i : Nat) (hi : i < input.size) :
      (a (u 11+u 12 - input.size + i)).toNat = Zstd.byteAt input i := by
    have := st.cursor.bound
    rw [keep.input _ (by omega) (by omega),st.cursor.bytes i hi]
  refine ⟨⟨st.cursor.bound,(read_same _ _ ?_).trans st.cursor.ptr,
    (read_same _ _ ?_).trans st.cursor.len,payload⟩,row st.ll (by decide),
    row st.off (by decide),row st.ml (by decide),(read_same _ _ ?_).trans st.matchPtr,
    (read_same _ _ ?_).trans st.offsets,(read_same _ _ ?_).trans st.base,
    (read_same _ _ ?_).trans st.recent,(read_same _ _ ?_).trans st.matchIndex,
    (read_same _ _ ?_).trans st.lengthIndex,(read_same _ _ ?_).trans st.offsetIndex⟩
  all_goals exact fun i lo hi => keep.stack i (by omega) (by omega) (by omega) (by omega) (by omega)

theorem RestartKept.history {first second third : Nat}
    (keep : RestartKept v u z a) (old : RecentAt domain z (u 10) first second third) :
    RecentAt domain a (u 10) first second third := by
  refine ⟨old.fits,old.region,(read_same _ _ ?_).trans old.one,
    (read_same _ _ ?_).trans old.two,(read_same _ _ ?_).trans old.three,old.low,old.mid,old.high⟩
  all_goals exact fun i lo hi => keep.frame i (by omega) (by omega)

end Block

structure LoopOutput (domain : Nat → Prop) (v u : Registers) (a : RAM) (pos : Nat) : Prop where
  fits : u 13+168 < 2^64
  mapped : Mapped domain 168 (u 13)
  base : readLE a 8 (u 13) = v 13
  position : readLE a 4 (u 13+8) = pos
  size : readLE a 4 (u 13+12) = v 14
  tape : readLE a 8 (u 13+16) = 0
  callback : readLE a 8 (u 13+160) = 0

structure RestartSlots (domain : Nat → Prop) (v u : Registers) (before a : RAM)
    (q : SequenceStart) (hist : Nat × Nat × Nat) (src tag literals pos : Nat)
    (spill : Nat := q.left) : Prop where
  saved : ReturnBytes v u before a
  out : LoopOutput domain v u a pos
  state : Block.StateSlots u (v 10) a q.input q.tables q.ll q.off q.ml
  history : Block.RecentAt domain a (u 10) hist.1 hist.2.1 hist.2.2
  left : readLE a 8 (Block.sp u+40) = spill
  ptr : readLE a 8 (Block.sp u+96) = src
  kind : readLE a 4 (Block.sp u+104) = tag
  remaining : readLE a 4 (Block.sp u+108) = literals
  input : ∀ i, i < u 12 → a (u 11 + i) = before (u 11 + i)
  rom : Link.Rodata domain dataAddress rodata a

theorem RestartSlots.payload {f : RunForm} {n tag src literals pos spill : Nat}
    {data tail : List Byte} {q : SequenceStart} {hist : Nat × Nat × Nat}
    (rs : RestartSlots domain v u (frameRAM v a) z q hist src tag literals pos spill)
    (ctx : DirectFirst domain v m w u t a)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (plain : tag ≤ 1) (fits : n < f.capacity) :
    ∀ i b, data[i]? = some b → (z (literalSource v f + i)).toNat = b.toNat := by
  obtain ⟨_,srcEq,bound,bytes⟩ := ctx.payload h plain fits
  have start : u 11 ≤ literalSource v f := by rw [← srcEq]; omega
  intro i b get
  have hi := (List.getElem?_eq_some_iff.mp get).choose
  have eq := rs.input (literalSource v f + i-u 11) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at eq
  rw [eq]
  exact bytes i b get

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
