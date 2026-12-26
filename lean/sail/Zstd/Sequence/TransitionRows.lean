import Zstd.Sequence.Initial
import Zstd.Sequence.Stores

/-! Each transition reads a byte width and a halfword base from the
    same row as the symbol. Installed tables determine the layout.
    The sequence table invariant supplies the bound on the width. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

structure TransitionRow (domain : Nat → Prop) (a : RAM) (p : Nat) (e : Zstd.Entry) : Prop where
  fits : p+3 < 2^64
  mapped : Mapped domain 4 p
  bits : readLE a 1 (p+3) = e.bits
  base : readLE a 2 p = e.base
  small : e.bits ≤ 9

variable {domain : Nat → Prop} {u : Registers} {m a : RAM} {work p : Nat}
  {q : SequenceStart} {e l o d : Zstd.Entry}

theorem TransitionRow.byte (row : TransitionRow domain a p e) : Mapped domain 1 (p+3) :=
  fun i lo hi => row.mapped i (by omega) (by omega)

theorem TransitionRow.half (row : TransitionRow domain a p e) : Mapped domain 2 p :=
  fun i lo hi => row.mapped i lo (by omega)

private theorem Installed.transitionRow {table : Zstd.Table} {index state : Nat}
    (installed : Installed u work a index table) (region : Region domain u m work)
    (kind : index < 3) (valid : state < 2^table.log)
    (hit : table.entries[state]? = some e) (small : e.bits ≤ 9) :
    TransitionRow domain a (work + tableOffset index + 4 * state) e := by
  have := region.dest
  have room := tableBounds kind
  unfold Table.capacity at room
  have : state < 2^Table.maxLog index :=
    Nat.lt_of_lt_of_le valid (Nat.pow_le_pow_right (by decide) installed.limit)
  obtain ⟨base,_,bits⟩ := installed.rows.2 state e hit
  exact ⟨by omega, fun i lo hi => region.table i (by omega) (by omega), bits, base, small⟩

theorem StateSlots.transitionRows (st : StateSlots u work a q.input q.tables q.ll q.off q.ml)
    (region : Region domain u m work) (bounds : q.Bounds)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (llSmall : l.bits ≤ 9) (offSmall : o.bits ≤ 9) (mlSmall : d.bits ≤ 9) :
    TransitionRow domain a (work+4*q.ll) l ∧
    TransitionRow domain a (work+2048+4*q.off) o ∧
    TransitionRow domain a (work+3072+4*q.ml) d :=
  ⟨st.ll.transitionRow region (by decide) bounds.lengths ll llSmall,
   st.off.transitionRow region (by decide) bounds.offsets off offSmall,
   st.ml.transitionRow region (by decide) bounds.matchLengths ml mlSmall⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
