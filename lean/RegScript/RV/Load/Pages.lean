import RegScript.RV.Load.ReuseLoaded
import RegScript.RV.Emit.State
import RegScript.RV.Emit.Start

namespace RegScript.RVReadLiterals
open RV64 RVSlot Zstd Zstd.LiteralSource
open RVEmitLiterals (Buffer Loaded OutputFields PageState Paging)
open RVDestination (Initial ownerPtr)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Output memory before the loader runs. Paging separates the literal
record from these spans. The reader and loader stack must also be clear. -/
structure PriorOutput (r : Registers) (f : Nat) (h : Prefix)
    (out base start visitor ctx last : Nat) (initial : RAM) (old : ByteArray) (m : RAM) : Prop where
  init : Initial m (schedule h) out base start old.size
  fields : OutputFields m out h.size visitor ctx last
  history : Buffer (schedule h) base h.size initial old m
  safe : ∀ p, (out ≤ p ∧ p < out+184) ∨
    (start ≤ p ∧ p < start+(schedule h).size) ∨
    (base ≤ p ∧ p < base+min h.size 131072) →
    (p < f ∨ f+640 ≤ p) ∧ (p < r 11 ∨ r 11+16 ≤ p)

theorem LoaderWrites.pages {r : Registers} {h : Prefix} {m after initial : RAM}
    {f sp out base start visitor ctx last : Nat} {old : ByteArray}
    {ss : List Segment}
    (result : LoaderWrites r f m after)
    (paging : Paging h sp out (r 13) base start)
    (prior : PriorOutput r f h out base start visitor ctx last initial old m)
    (loaded : Loaded after sp out (r 13) base (min h.size 131072) (r 10) (remaining ss) ss) :
    PageState h sp out (r 13) base start (r 10) visitor ctx last (remaining ss)
      initial old ss after := by
  have record (p : Nat) (lo : out ≤ p) (hi : p < out+184) : after p = m p := by
    obtain ⟨stack, reader⟩ := prior.safe p (.inl ⟨lo, hi⟩)
    have := paging.stable.2
    exact result p stack (by omega) reader
  have history : Buffer (schedule h) base h.size initial old after := by
    apply prior.history.same
    intro i hi
    obtain ⟨stack, reader⟩ := prior.safe (base+i) (.inr (.inr ⟨by omega, by omega⟩))
    have := paging.apart
    exact result _ stack (by omega) reader
  refine ⟨?_, prior.fields.same record, history, loaded⟩
  refine ⟨(read_same _ _ fun p _ _ => record p (by omega) (by omega)).trans prior.init.position,
    (read_same _ _ fun p _ _ => record p (by omega) (by omega)).trans prior.init.buffer,
    (read_same _ _ fun p _ _ => record p (by omega) (by omega)).trans prior.init.pointer, ?_,
    fun h => (read_same _ _ fun p _ _ => record p (by omega) (by omega)).trans
      (prior.init.current h), ?_⟩
  · intro i hi
    obtain ⟨stack, reader⟩ := prior.safe (start+i) (.inr (.inl ⟨by omega, by omega⟩))
    have := paging.tapeLit
    rw [result _ stack (by omega) reader]
    exact prior.init.bytes i hi
  intro slot page bound owns
  refine Eq.trans (read_same _ _ ?_) (prior.init.table slot page bound owns)
  intro p lo hi
  unfold ownerPtr at lo hi
  exact record p (by omega) (by omega)

/-- The emitter's final RAM still contains the same tree, including
after the last cursor has been consumed and the literal list is empty. -/
theorem ReuseArea.after_emit {r q : Registers} {f src n sp out base cap work : Nat}
    {m after : RAM} {tree : Huffman}
    (area : ReuseArea r f src n sp out base cap work)
    (table : RVCopyLiterals.TableMemory m tree (r 10) work)
    (unchanged : RVEmitLiterals.Unchanged out (r 13) base cap
      (RVEmitLiterals.savedRam q sp m) after) :
    RVCopyLiterals.TableMemory after tree (r 10) work := by
  have same (p : Nat) (live : (r 10 ≤ p ∧ p < r 10+12) ∨
      (work+5120 ≤ p ∧ p < work+9216)) : after p = m p := by
    have frame := area.frame
    have entries := area.table
    unfold RVEmitLiterals.StableSpan at frame entries
    have := area.emit.frameSafe
    have := area.emit.tableSafe
    have := area.emit.frameAway
    have := area.emit.tableAway
    exact (unchanged p (by omega) (by omega) (by omega)).trans
      (FullFrame.saves_outside q sp m p (by omega))
  exact ⟨table.filled,
    (read_same _ _ fun p _ _ => same p (.inl ⟨by omega, by omega⟩)).trans table.logAt,
    (read_same _ _ fun p _ _ => same p (.inl ⟨by omega, by omega⟩)).trans table.workAt,
    table.stored.same table.filled fun p lo hi => same p (.inr ⟨lo, hi⟩)⟩

end RegScript.RVReadLiterals
