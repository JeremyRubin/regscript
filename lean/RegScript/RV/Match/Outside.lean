import RegScript.RV.Match.State

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd

/-- Bytes outside the saved frame, cursor, owner and current-page
fields, physical buffer and enabled last-use table. -/
def Outside (h : Prefix) (f out base last p : Nat) : Prop :=
  (p < f ∨ f+112 ≤ p) ∧
  (p < out+8 ∨ out+12 ≤ p) ∧
  (p < out+24 ∨ out+160 ≤ p) ∧
  (p < base ∨ base+min h.size 131072 ≤ p) ∧
  (last = 0 ∨ p < last ∨ last+2*((h.size+2047)/2048) ≤ p)

/-- One completed fragment leaves these bytes intact up to the point
where a visitor can run. -/
theorem outside_step {h : Prefix} {f out base last pos dist dst n : Nat}
    {mem after bytes : RAM}
    (updated : RVDestination.post mem after (schedule h) out base pos)
    (lo : base ≤ dst) (hi : dst+n ≤ base+min h.size 131072)
    (present : pos < h.size) {p : Nat} (outside : Outside h f out base last p) :
    storeLE (Physical.filled (markUse after last pos dist) bytes pos dist dst n)
      4 (out+8) (pos+n) p = mem p := by
  obtain ⟨_, cursor, record, buffer, table⟩ := outside
  rw [store_outside _ _ _ _ _ (by omega)]
  refine Eq.trans ?_ (updated.outside p record)
  exact unchanged_region (addr := p) (len := 1) lo hi (by omega)
    (fun _ => by omega) p (Nat.le_refl _) (by omega)

/-- Bytes outside the match writes are unchanged when every visitor
also preserves them. -/
def Respects (h : Prefix) (f out base last : Nat) (watch : Nat → Prop) (before after : RAM) :=
  ∀ p, Outside h f out base last p → watch p → after p = before p

variable {h : Prefix} {f out base last : Nat} {watch : Nat → Prop} {before m after : RAM}

theorem Respects.trans (one : Respects h f out base last watch before m)
    (two : Respects h f out base last watch m after) :
    Respects h f out base last watch before after :=
  fun p outside seen => (two p outside seen).trans (one p outside seen)

theorem Respects.saved {r : Registers} :
    Respects h f out base last watch before (applyStores (FullFrame.saves r f) before) :=
  fun p outside _ => FullFrame.saves_outside _ _ _ p outside.1

theorem Respects.install {tape : ByteArray} {pos : Nat}
    (update : RVDestination.post before after tape out base pos) :
    Respects h f out base last watch before after :=
  fun p outside _ => update.outside p outside.2.2.1

end RegScript.RVPagedMatch
