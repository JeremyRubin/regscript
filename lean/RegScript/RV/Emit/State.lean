import RegScript.RV.Emit.Output
import RegScript.RV.Emit.Preserve
import RegScript.RV.Emit.Replay
import RegScript.RV.Emit.Frame

namespace RegScript.RVEmitLiterals
open RV64 RVSlot Zstd

/-- Fixed allocation for one paged literal call. The schedule and
slot buffer are the same regions used by match execution. -/
structure Paging (h : Prefix) (sp out lit base start : Nat) : Prop where
  paged : start ≠ 0
  record : out+184 ≤ 2^64
  literals : lit+92 ≤ 2^64
  room : base+min h.size 131072 ≤ 2^64
  backing : start+(schedule h).size ≤ 2^64
  output : sp+112 ≤ out ∨ out+184 ≤ sp
  stable : StableSpan sp out lit 92
  buffer : StableSpan sp out base (min h.size 131072)
  tape : StableSpan sp out start (schedule h).size
  apart : lit+92 ≤ base ∨ base+min h.size 131072 ≤ lit
  tapeLit : lit+92 ≤ start ∨ start+(schedule h).size ≤ lit
  tapeData : start+(schedule h).size ≤ base ∨ base+min h.size 131072 ≤ start

/-- Logical output prefix and remaining literal segments represented by
the current RAM. This is also the state handed back to the caller. -/
structure PageState (h : Prefix) (sp out lit base start header visitor ctx last left : Nat)
    (initial : RAM) (old : ByteArray) (ss : List LiteralSource.Segment) (m : RAM) : Prop where
  init : RVDestination.Initial m (schedule h) out base start old.size
  fields : OutputFields m out h.size visitor ctx last
  history : Buffer (schedule h) base h.size initial old m
  input : Loaded m sp out lit base (min h.size 131072) header left ss

/-- No iteration can touch any other memory after the prologue. In
particular, this protects the saved registers even on a bit error. -/
def Unchanged (out lit base cap : Nat) (before after : RAM) : Prop :=
  ∀ p, (p < out ∨ out+184 ≤ p) → (p < lit ∨ lit+92 ≤ p) →
    (p < base ∨ base+cap ≤ p) → after p = before p

variable {h : Prefix} {sp out lit base start cap : Nat} {before after m : RAM}

theorem Unchanged.trans (first : Unchanged out lit base cap before m)
    (rest : Unchanged out lit base cap m after) : Unchanged out lit base cap before after :=
  fun p a b c => (rest p a b c).trans (first p a b c)

theorem Unchanged.saved {r : Registers}
    (same : Unchanged out lit base (min h.size 131072) m after)
    (layout : Paging h sp out lit base start) (saved : Saved r sp before m) :
    Saved r sp before after := by
  have := layout.output
  have frame := layout.stable.1
  have data := layout.buffer.1
  intro p lo hi
  exact (same p (by omega) (by omega) (by omega)).trans (saved p lo hi)

end RegScript.RVEmitLiterals
