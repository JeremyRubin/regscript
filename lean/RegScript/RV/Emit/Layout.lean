import RegScript.RV.Emit.Tail

namespace RegScript.RVEmitLiterals
open RV64 RV64.FullFrame

/-- Plain and repeated literals only touch the first sixteen bytes
of the literal record. Source permissions depend on the mode. -/
structure Input (r : Registers) (m : RAM) (f out lit base pos n left src kind : Nat)
    : Prop extends Contiguous r m f out lit base pos n kind where
  enough : n ≤ left
  small : left < 2^31
  frameAway : base+pos+n ≤ f ∨ f+112 ≤ base+pos
  recordAway : base+pos+n ≤ lit ∨ lit+16 ≤ base+pos
  outputAway : base+pos+n ≤ out ∨ out+24 ≤ base+pos
  source : readLE m 8 lit = src
  count : readLE m 4 (lit+12) = left

variable {r : Registers} {m : RAM} {f out lit base pos n left src kind : Nat}

theorem Input.bounds (h : Input r m f out lit base pos n left src kind) :
    Bounds lit f n left := ⟨h.valid, h.away, h.enough, h.small⟩

theorem Input.intact (h : Input r m f out lit base pos n left src kind) {after : RAM}
    (outside : ∀ p, p < base+pos ∨ base+pos+n ≤ p → after p = advanced r f m out pos n p) :
    Saved r f m after ∧ readLE after 4 (lit+12) = left ∧ readLE after 8 lit = src := by
  have same (p : Nat) (lo : lit ≤ p) (hi : p < lit+16) : after p = m p := by
    have := h.recordAway
    have sep := h.separateLit
    have space := h.away
    rw [outside _ (by omega), advanced, store_outside _ _ _ _ _ (by omega)]
    exact saves_outside _ _ _ _ (by omega)
  refine ⟨?_, Eq.trans (read_same _ _ ?_) h.count, Eq.trans (read_same _ _ ?_) h.source⟩
  · intro p lo hi
    have := h.frameAway
    have sep := h.separate
    rw [outside _ (by omega), advanced, store_outside _ _ _ _ _ (by omega)]
    rfl
  all_goals intro p lo hi; exact same p (by omega) (by omega)

theorem Input.source_saved (h : Input r m f out lit base pos n left src kind) :
    readLE (advanced r f m out pos n) 8 lit = src :=
  (h.intact (after := advanced r f m out pos n) (fun _ _ => rfl)).2.2

theorem Input.short (h : Input r m f out lit base pos n left src kind) : n < 2^31 :=
  Nat.lt_of_le_of_lt h.enough h.small

end RegScript.RVEmitLiterals
