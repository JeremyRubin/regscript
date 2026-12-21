import RegScript.RV.Copy.Host

namespace RegScript.RVCopyLiterals
open RV64

set_option maxRecDepth 8192

def savedRam (r : Registers) (f : Nat) (m : RAM) := applyStores (saves r f) m

/-- Only the first 16 bytes of Literals are accessed for plain and
repeated data. The input spans are different for the two modes. -/
structure Input (r : Registers) (m : RAM) (f lit dst n left src kind : Nat) : Prop where
  stack : Stack r f
  bounds : Bounds lit f n left
  ptr : r 11 = lit
  dest : r 12 = dst
  len : r 13 = n
  room : dst+n ≤ 2^64
  frameAway : dst+n ≤ f ∨ f+64 ≤ dst
  recordAway : dst+n ≤ lit ∨ lit+16 ≤ dst
  source : readLE m 8 lit = src
  mode : readLE m 4 (lit+8) = kind
  count : readLE m 4 (lit+12) = left

variable {r : Registers} {m : RAM} {f lit dst n left src kind : Nat}

theorem Input.chosen (h : Input r m f lit dst n left src kind) (k : Nat) :
    ∃ s, (linked copyLiteralsBytes (k+12) r).drive m =
      (execute rv code k (if rv.signed 32 kind = 0 then 24 else 12) s).drive (savedRam r f m) ∧
      Cursor r f lit n s ∧ s 12 = dst ∧ s 13 = rv.signed 32 kind ∧ s 10 = r 10 := by
  have space := h.bounds.valid
  have same : readLE (savedRam r f m) 4 (lit+8) = kind := by
    refine Eq.trans (read_same _ _ ?_) h.mode
    intro p lo hi
    have := h.bounds.separate
    exact saves_outside _ _ _ _ (by omega)
  refine ⟨args rv (put r 2 f) kind, ?_, ⟨(Frame.enter r f).args kind, ?_, ?_⟩, h.dest, rfl, rfl⟩
  · rw [enter h.stack (k+4), choose]
    have addr : rv.plus (put r 2 f 11) 8 = lit+8 := by
      change rv.plus (r 11) 8 = _
      rw [h.ptr, plus_fits (by omega)]
    unfold savedRam at same
    rw [addr, Trace.drive, same]
    split <;> rfl
  · exact (move (h.stack.fits 13)).trans h.len
  · exact (move (h.stack.fits 11)).trans h.ptr

/-- Output writes leave both the frame and the live fields intact. -/
theorem Input.intact (h : Input r m f lit dst n left src kind) {after : RAM}
    (outside : ∀ p, p < dst ∨ dst+n ≤ p → after p = savedRam r f m p) :
    Saved r f m after ∧ readLE after 4 (lit+12) = left ∧ readLE after 8 lit = src := by
  have same (p : Nat) (lo : lit ≤ p) (hi : p < lit+16) : after p = m p := by
    have := h.recordAway
    have sep := h.bounds.separate
    rw [outside _ (by omega)]
    exact saves_outside _ _ _ _ (by omega)
  refine ⟨?_, Eq.trans (read_same _ _ ?_) h.count, Eq.trans (read_same _ _ ?_) h.source⟩
  · intro p lo hi
    have := h.frameAway
    exact outside p (by omega)
  all_goals intro p lo hi; exact same p (by omega) (by omega)

theorem Input.source_saved (h : Input r m f lit dst n left src kind) :
    readLE (savedRam r f m) 8 lit = src :=
  (h.intact (after := savedRam r f m) (fun _ _ => rfl)).2.2

theorem Input.dstFits (h : Input r m f lit dst n left src kind) : dst < 2^64 :=
  h.dest ▸ h.stack.fits 12

theorem Input.small (h : Input r m f lit dst n left src kind) : n < 2^31 :=
  Nat.lt_of_le_of_lt h.bounds.enough h.bounds.small

theorem byte_read (mem : RAM) (a : Nat) : readLE mem 1 a = (mem a).toNat := by
  simp [readLE]

end RegScript.RVCopyLiterals
