import Zstd.Huffman.CanonicalCells

/-! Updating one rank after a symbol preserves its peers, the
    weight byte array and all completed symbols in the table. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Canonical

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {v : Registers} {a m : RAM} {ws done rest : List Nat}
  {log w : Nat}

def writtenRAM (v : Registers) (a : RAM) (ws done : List Nat) (log w : Nat) :=
  let first := cursor ws done w
  let count := 2^(w-1)
  let b := stamp v a first (packed log done.length w) count
  storeLE b 4 (Histogram.slot v w) (first+count)

theorem Input.symbolBound (h : Input domain v m ws log) (part : ws = done ++ w::rest) :
    done.length < 256 := by
  have := h.small
  rw [part,List.length_append,List.length_cons] at this
  omega

theorem Input.wordBound (h : Input domain v m ws log) (part : ws = done ++ w::rest) :
    packed log done.length w < 65536 := by
  have := h.symbolBound part
  have := h.hi
  unfold packed
  omega

theorem Progress.weight (mem : Progress v m a ws done log) (h : Input domain v m ws log)
    (part : ws = done ++ w::rest) : readLE a 1 (v 2+212+done.length) = w := by
  have := h.symbolBound part
  have := h.apart
  have read := h.data done.length w (by
    rw [part,List.getElem?_append_right (by omega),Nat.sub_self]
    rfl)
  rw [readLE,mem.stable _ (.inl (by omega)) (.inl (by omega)),read]
  simp [readLE]

theorem Progress.skip (mem : Progress v m a ws done log) :
    Progress v m a ws (done ++ [0]) log := by
  refine ⟨mem.stable,?_,mem.written.skip⟩
  intro w lo hi
  rw [mem.ranks w lo hi]
  simp [cursor,Ne.symm (Nat.ne_of_gt lo)]

theorem Progress.add (mem : Progress v m a ws done log) (h : Input domain v m ws log)
    (part : ws = done ++ w::rest) (pos : 0 < w) :
    Progress v m (writtenRAM v a ws done log w) ws (done ++ [w]) log := by
  have := h.apart
  have := h.cap
  have := h.hi
  have small := h.present part
  have room := h.room part pos
  let off := cursor ws done w
  let size := 2^(w-1)
  let b := stamp v a off (packed log done.length w) size
  have data (i : Nat) : readLE (writtenRAM v a ws done log w) 2 (cell v i) =
      readLE b 2 (cell v i) := by
    apply read_same
    unfold cell
    exact fun p lo hi => store_outside _ _ _ _ _ (by unfold Histogram.slot; omega)
  refine ⟨?_,?_,mem.written.add part pos ?_ ?_⟩
  · intro p outside away
    rw [writtenRAM,store_outside _ _ _ _ _ (by unfold Histogram.slot; unfold Outside at outside; omega),
      stamp.outside _ _ _ _ _ _ (by unfold cell at away ⊢; omega)]
    exact mem.stable p outside away
  · intro x lo hi
    by_cases eq : w = x
    · subst x
      rw [writtenRAM,read_store _ _ _ _ (by omega),cursor.next]
    have same : readLE (writtenRAM v a ws done log w) 4 (Histogram.slot v x) =
        readLE a 4 (Histogram.slot v x) := by
      apply read_same
      unfold Histogram.slot
      intro p pLo pHi
      rw [writtenRAM,store_outside _ _ _ _ _ (by unfold Histogram.slot; omega)]
      exact stamp.outside _ _ _ _ _ _ (.inl (by unfold cell; omega))
    rw [same,mem.ranks x lo hi]
    simp [cursor,eq]
  · intro j inside
    rw [data]
    exact stamp.read _ _ _ (h.wordBound part) inside
  intro i away
  rw [data]
  apply read_same
  intro p lo hi
  exact stamp.outside _ _ _ _ _ _ (by unfold cell at lo hi ⊢; unfold off size; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Canonical
