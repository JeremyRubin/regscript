import Zstd.Sequence.Layout

/-! The log and each four-byte row of an installed table survive
    writes to either of the other sequence alphabets. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {domain : Nat → Prop} {u r : Registers} {orig m z : RAM}
  {work i j : Nat} {table : Zstd.Table}

theorem Destination.installed (dst : Destination u r work i)
    (rows : Build.TableAt (r 12) z table) (log : readLE z 4 (Table.logAddress r) = table.log)
    (limit : table.log ≤ Table.maxLog (r 13)) : Installed u work z i table := by
  rw [dst.table] at rows
  rw [Table.logAddress,dst.state,dst.kind] at log
  rw [dst.kind] at limit
  exact ⟨rows,log,limit⟩

/-- Only populated rows need to agree, even if the workspace reserves
    space for a larger table. -/
theorem Installed.congr (row : Installed u work m i table)
    (log : ∀ p, tableLog u i ≤ p → p < tableLog u i+4 → z p = m p)
    (rows : ∀ p, work + tableOffset i ≤ p →
      p < work + tableOffset i + 4 * 2^table.log → z p = m p) :
    Installed u work z i table := by
  refine ⟨⟨row.rows.1,?_⟩,(read_same _ _ log).trans row.log,row.limit⟩
  intro k e found
  have idx := (Array.getElem?_eq_some_iff.mp found).choose
  rw [row.rows.1] at idx
  obtain ⟨base,sym,bits⟩ := row.rows.2 k e found
  exact ⟨(read_same _ _ (fun p lo hi => rows p (by omega) (by omega))).trans base,
    (read_same _ _ (fun p lo hi => rows p (by omega) (by omega))).trans sym,
    (read_same _ _ (fun p lo hi => rows p (by omega) (by omega))).trans bits⟩

private theorem disjoint (valid : i < 3) (sel : j < 3) (ne : i ≠ j) :
    tableOffset i + Table.capacity i ≤ tableOffset j ∨
    tableOffset j + Table.capacity j ≤ tableOffset i := by
  have all : ∀ a b : Fin 3, a.val ≠ b.val →
      tableOffset a.val + Table.capacity a.val ≤ tableOffset b.val ∨
      tableOffset b.val + Table.capacity b.val ≤ tableOffset a.val := by decide +kernel
  exact all ⟨i,valid⟩ ⟨j,sel⟩ ne

theorem Installed.keep (row : Installed u work m i table) (h : Region domain u orig work)
    (dst : Destination u r work j) (valid : i < 3) (sel : j < 3) (ne : i ≠ j)
    (keep : Table.Kept r m z) : Installed u work z i table := by
  have := h.input.top
  have := h.frame
  have := h.above
  have separate := disjoint valid sel ne
  have bound : 4 * 2^table.log ≤ Table.capacity i :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) row.limit)
  rw [Table.Kept,dst.stack,dst.data,Table.logAddress,dst.state,dst.table,dst.kind] at keep
  apply row.congr
  · intro p lo hi
    unfold tableLog at lo hi
    exact keep p (.inr (by omega)) (.inr (by omega)) (by omega) (.inl (by omega))
  intro p lo hi
  exact keep p (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
