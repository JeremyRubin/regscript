import RegScript.RV.Emit.Source

namespace RegScript.RVEmitLiterals.Entropy
open RV64 Zstd
open RVCopyLiterals (Lane Layout Cursors LiveSuffix)

variable {m after : RAM} {sp out lit base cap header work stream avail segment left kind dst n : Nat}
  {tree : Huffman} {ls : List Lane}

private theorem away (c : Cursors m sp lit base cap segment stream left avail ls) :
    ∀ l ∈ ls, base+cap ≤ l.base ∨ l.base+l.input.size ≤ base := by
  induction c with
  | nil => simp
  | cons lane _ _ ih => exact List.forall_mem_cons.mpr ⟨lane.away, ih⟩

/-- Changing the destination affects only the separation proof of each lane. -/
private theorem retarget (c : Cursors m sp lit base cap segment stream left avail ls)
    (separate : ∀ l ∈ ls, dst+n ≤ l.base ∨ l.base+l.input.size ≤ dst) :
    Cursors m sp lit dst n segment stream left avail ls := by
  induction c with
  | nil => exact .nil
  | cons lane bound _ ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp separate
    exact .cons { lane with away := head } bound (ih tail)

variable (h : Entropy m sp out lit base cap header work stream avail segment left kind tree ls)
include h

/-- Restrict the output allocation to the fragment selected by the page table. -/
theorem take (lo : base ≤ dst) (hi : dst+n ≤ base+cap) :
    Layout sp lit header work dst n ∧ Cursors m sp lit dst n segment stream left avail ls := by
  have layout := (h.layout.rest (dst-base) (by omega)).take (n := n) (by omega)
  rw [Nat.add_sub_of_le lo] at layout
  refine ⟨layout, retarget h.cursors ?_⟩
  intro l live
  have := away h.cursors l live
  omega

/-- The next page may use any slot, even one before the current fragment.
Each surviving lane still reads the same backing bytes as its original lane. -/
theorem next {rest : List LiteralSource.Segment} (lo : base ≤ dst) (hi : dst+n ≤ base+cap)
    (kept : ∀ p, (p < dst ∨ dst+n ≤ p) → (p < lit+12 ∨ lit+92 ≤ p) → after p = m p)
    (count : readLE after 4 (lit+12) = left-n)
    (suffix : LiveSuffix after tree sp lit (dst+n) 0 segment (left-n) ls rest) :
    Loaded after sp out lit base cap header (left-n) rest := by
  obtain ⟨ls', stream', avail', rfl, cursors, index, width, balance, origin⟩ := suffix
  have live (l' : Lane) (member : l' ∈ ls') :
      (base+cap ≤ l'.base ∨ l'.base+l'.input.size ≤ base) ∧
      StableSpan sp out l'.base l'.input.size := by
    obtain ⟨l, old, src, data⟩ := origin l' member
    rw [src, data]
    exact ⟨away h.cursors l old, h.sources l old⟩
  refine .coded ⟨h.layout, h.table.same h.layout ?_, retarget cursors (fun l hl => (live l hl).1),
    ?_, h.compressed, count, index, width, h.small, balance, h.frame, h.huffman,
    fun l hl => (live l hl).2⟩
  · intro p hp
    obtain ⟨_, record, output⟩ := hp
    exact kept p (by omega) (by omega)
  · refine Eq.trans (read_same _ _ ?_) h.mode
    intro p start stop
    have := h.layout.separate
    exact kept p (by omega) (by omega)

end RegScript.RVEmitLiterals.Entropy
