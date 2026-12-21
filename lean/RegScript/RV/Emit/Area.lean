import RegScript.RV.Emit.Start
import RegScript.RV.Copy.Cursors

namespace RegScript.RVEmitLiterals
open RV64 RV64.FullFrame Zstd
open RVCopyLiterals (Cursors Lane Layout TableMemory)

/-- Inputs live across the emitter's stack saves and early position store. -/
def SafeSpan (sp out start n : Nat) : Prop :=
  (start+n ≤ sp ∨ sp+112 ≤ start) ∧ (start+n ≤ out+8 ∨ out+12 ≤ start)

/-- The common literal loop uses the standalone copy layout. Its enclosing
emitter saves a larger frame and advances the output before decoding. -/
structure CodedInput (r : Registers) (m : RAM) (sp out lit base pos n kind work : Nat)
    (ls : List Lane) : Prop extends Contiguous r m sp out lit base pos n kind where
  layout : Layout sp lit (r 10) work (base+pos) n
  awayLit : lit+92 ≤ sp ∨ sp+112 ≤ lit
  outputLit : lit+92 ≤ out ∨ out+24 ≤ lit
  awayDst : base+pos+n ≤ sp ∨ sp+112 ≤ base+pos
  outputDst : base+pos+n ≤ out ∨ out+24 ≤ base+pos
  header : SafeSpan sp out (r 10) 12
  huffman : SafeSpan sp out (work+5120) 4096
  sources : ∀ l ∈ ls, SafeSpan sp out l.base l.input.size

variable {r : Registers} {m after : RAM} {sp out lit base pos n kind work : Nat}
  {ls : List Lane} {tree : Huffman}

private theorem unchanged {start len : Nat} (safe : SafeSpan sp out start len)
    (p : Nat) (lo : start ≤ p) (hi : p < start+len) :
    advanced r sp m out pos n p = m p := by
  obtain ⟨frame, cursor⟩ := safe
  rw [advanced, store_outside _ _ _ _ _ (by omega)]
  exact saves_outside _ _ _ _ (by omega)

namespace CodedInput

variable (h : CodedInput r m sp out lit base pos n kind work ls)
include h

private theorem literal (p : Nat) (lo : lit ≤ p) (hi : p < lit+92) :
    advanced r sp m out pos n p = m p :=
  unchanged ⟨h.awayLit, by have := h.outputLit; omega⟩ p lo hi

theorem read (d : Nat) (bound : d ≤ 88) :
    readLE (advanced r sp m out pos n) 4 (lit+d) = readLE m 4 (lit+d) :=
  read_same _ _ fun p _ _ => h.literal p (by omega) (by omega)

theorem table (stored : TableMemory m tree (r 10) work) :
    TableMemory (advanced r sp m out pos n) tree (r 10) work := by
  have header (p : Nat) (lo : r 10 ≤ p) (hi : p < r 10+12) :
      advanced r sp m out pos n p = m p := unchanged h.header p lo hi
  exact ⟨stored.filled,
    (read_same _ _ fun p _ _ => header p (by omega) (by omega)).trans stored.logAt,
    (read_same _ _ fun p _ _ => header p (by omega) (by omega)).trans stored.workAt,
    stored.stored.same stored.filled fun p lo hi => unchanged h.huffman p lo (by omega)⟩

theorem cursors {segment stream left avail : Nat}
    (c : Cursors m sp lit (base+pos) n segment stream left avail ls) :
    Cursors (advanced r sp m out pos n) sp lit (base+pos) n segment stream left avail ls := by
  have same := h.literal
  have sources := h.sources
  clear h
  induction c with
  | nil => exact .nil
  | @cons i left l rest lane bound tail ih =>
    have index := lane.index
    obtain ⟨live, future⟩ := List.forall_mem_cons.mp sources
    refine .cons { lane with address := ?_, remaining := ?_, data := ?_ } bound (ih future)
    · exact (read_same _ _ fun p _ _ => same p (by omega) (by omega)).trans lane.address
    · exact (read_same _ _ fun p _ _ => same p (by omega) (by omega)).trans lane.remaining
    · intro j hj
      rw [unchanged live (l.base+j) (by omega) (by omega), lane.data j hj]

/-- Even a failed stream may have changed the literal cursors and
destination. The saved caller and advanced output position survive. -/
theorem finish (stored : TableMemory m tree (r 10) work)
    (kept : ∀ p, (p < base+pos ∨ base+pos+n ≤ p) → (p < lit+12 ∨ lit+92 ≤ p) →
      after p = advanced r sp m out pos n p) :
    Saved r sp m after ∧ readLE after 4 (out+8) = pos+n ∧
      TableMemory after tree (r 10) work ∧ readLE after 4 (lit+8) = kind := by
  refine ⟨?_, ?_, (h.table stored).same h.layout ?_, ?_⟩
  · intro p lo hi
    have := h.awayLit
    have dst := h.awayDst
    have cursor := h.separate
    rw [kept p (by omega) (by omega), advanced, store_outside _ _ _ _ _ (by omega)]
    rfl
  · refine Eq.trans (read_same _ _ ?_) (read_store (savedRam r sp m) _ _ _ h.limit)
    intro p lo hi
    have := h.outputLit
    have dst := h.outputDst
    exact kept p (by omega) (by omega)
  · intro p hp
    exact kept p hp.2.2 (by have := hp.2.1; omega)
  · refine Eq.trans (read_same _ _ ?_) h.mode
    intro p lo hi
    have := h.layout.separate
    exact (kept p (by omega) (by omega)).trans (h.literal p (by omega) (by omega))

end CodedInput
end RegScript.RVEmitLiterals
