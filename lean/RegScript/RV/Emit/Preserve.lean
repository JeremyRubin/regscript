import RegScript.RV.Emit.Source

namespace RegScript.RVEmitLiterals
open RV64 Zstd Zstd.LiteralSource
open RVCopyLiterals (Cursors TableMemory Lane)

set_option maxHeartbeats 600000

variable {m after : RAM} {sp out lit base cap header left : Nat} {ss : List Segment}

/-- Saves, owner installation and advance update disjoint ranges in
the stack and output record. No live input lies in either range. -/
def PreservesInput (m after : RAM) (sp out : Nat) :=
  ∀ p, (p < sp ∨ sp+112 ≤ p) → (p < out ∨ out+184 ≤ p) → after p = m p

theorem PreservesInput.byte {a n : Nat} (keep : PreservesInput m after sp out)
    (safe : StableSpan sp out a n) (p : Nat) (lo : a ≤ p) (hi : p < a+n) : after p = m p := by
  obtain ⟨stack, record⟩ := safe
  exact keep p (by omega) (by omega)

theorem PreservesInput.read {a n d w : Nat} (keep : PreservesInput m after sp out)
    (safe : StableSpan sp out a n) (lo : a ≤ d) (hi : d+w ≤ a+n) :
    readLE after w d = readLE m w d :=
  read_same _ _ fun p _ _ => keep.byte safe p (by omega) (by omega)

private theorem transfer_flat {src len kind : Nat} (h : Flat m sp out lit base cap src len left kind)
    (safe : StableSpan sp out lit 92) (keep : PreservesInput m after sp out) :
    Flat after sp out lit base cap src len left kind :=
  ⟨(keep.read safe (by omega) (by omega)).trans h.pointer,
    (keep.read safe (by omega) (by omega)).trans h.mode,
    (keep.read safe (by omega) (by omega)).trans h.count, h.stable, h.buffer, h.record⟩

private theorem transfer_cursors {segment stream avail : Nat} {ls : List Lane}
    (c : Cursors m sp lit base cap segment stream left avail ls)
    (sources : ∀ l ∈ ls, StableSpan sp out l.base l.input.size)
    (safe : StableSpan sp out lit 92) (keep : PreservesInput m after sp out) :
    Cursors after sp lit base cap segment stream left avail ls := by
  induction c with
  | nil => exact .nil
  | @cons i count l rest lane bound tail ih =>
    have idx := lane.index
    refine .cons ⟨idx, lane.live, lane.buffer, lane.backed, lane.fits, lane.away, lane.safe,
      lane.stack, ?_, ?_, ?_⟩ bound (ih fun x hx => sources x (by simp [hx]))
    · exact (keep.read safe (by omega) (by omega)).trans lane.address
    · exact (keep.read safe (by omega) (by omega)).trans lane.remaining
    · intro j hj
      rw [keep.byte (sources l (by simp)) _ (by omega) (by omega), lane.data j hj]

theorem Loaded.same (loaded : Loaded m sp out lit base cap header left ss)
    (safe : StableSpan sp out lit 92) (keep : PreservesInput m after sp out) :
    Loaded after sp out lit base cap header left ss := by
  cases loaded with
  | empty count => exact .empty ((keep.read safe (by omega) (by omega)).trans count)
  | plain raw fits backed =>
    refine .plain (transfer_flat raw safe keep) fits ⟨backed.1, ?_⟩
    intro i hi
    rw [keep.byte raw.stable _ (by omega) (by omega), backed.2 i hi]
  | repeated rle byte =>
    exact .repeated (transfer_flat rle safe keep)
      ((keep.byte rle.stable _ (by omega) (by omega)).trans byte)
  | @coded work stream avail segment n kind tree ls h =>
    have table : TableMemory after tree header work :=
      ⟨h.table.filled, (keep.read h.frame (by omega) (by omega)).trans h.table.logAt,
        (keep.read h.frame (by omega) (by omega)).trans h.table.workAt,
        h.table.stored.same h.table.filled fun p _ _ => keep.byte h.huffman p (by omega) (by omega)⟩
    exact .coded (ls := ls) (work := work) (stream := stream) (avail := avail)
      (segment := segment) (kind := kind) (tree := tree)
      ⟨h.layout, table, transfer_cursors h.cursors h.sources safe keep,
        (keep.read safe (by omega) (by omega)).trans h.mode, h.compressed,
        (keep.read safe (by omega) (by omega)).trans h.count,
        (keep.read safe (by omega) (by omega)).trans h.index,
        (keep.read safe (by omega) (by omega)).trans h.width, h.small,
        (keep.read safe (by omega) (by omega)).trans h.balance, h.frame, h.huffman, h.sources⟩

end RegScript.RVEmitLiterals
