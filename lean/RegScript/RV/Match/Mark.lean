import RegScript.RV.Match.State

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd

/-- Saving the caller's registers leaves each last-use entry unchanged. -/
theorem table_saved {r : Registers} {h : Prefix} {f out base start last src : Nat} {mem : RAM}
    (layout : Layout r h f out base start last) (enabled : last ≠ 0)
    (bound : src*2048 < h.size) :
    readLE (applyStores (saves r f) mem) 2 (last+2*src) = readLE mem 2 (last+2*src) := by
  have away := (layout.table src bound).2.2.1 enabled
  exact read_same _ _ fun p _ _ => saves_outside r f mem p (by omega)

/-- A completed fragment records the destination page at its source page.
The copy, cursor update and visitor preserve the entire last-use table. -/
theorem table_step {r : Registers} {h : Prefix}
    {f out base start last pos dist dst n src : Nat} {mem after bytes ram : RAM}
    (layout : Layout r h f out base start last)
    (updated : RVDestination.post mem after (schedule h) out base pos)
    (lo : base ≤ dst) (hi : dst+n ≤ base+min h.size 131072)
    (present : pos < h.size) (cap : h.size ≤ 4000000)
    (intact : Protected h f out base start last
      (storeLE (Physical.filled (markUse after last pos dist) bytes pos dist dst n)
        4 (out+8) (pos+n)) ram)
    (enabled : last ≠ 0) (bound : src*2048 < h.size) :
    readLE ram 2 (last+2*src) =
      if (pos-dist)/2048 = src then pos/2048 else readLE mem 2 (last+2*src) := by
  have apart := (layout.table src bound).2.1 enabled
  have outside := (layout.table src bound).2.2.2.2 enabled
  have old : readLE ram 2 (last+2*src) =
      readLE (markUse after last pos dist) 2 (last+2*src) := by
    apply read_same
    intro p lower upper
    rw [intact.table enabled p (by omega) (by omega), store_outside _ _ _ _ _ (by omega),
      Physical.filled, if_neg (by omega)]
  rw [old, markUse, if_neg enabled]
  by_cases same : (pos-dist)/2048 = src
  · rw [if_pos same, same]
    exact read_store _ _ _ _ (by omega)
  · rw [if_neg same]
    apply read_same
    intro p lower upper
    rw [store_outside _ _ _ _ _ (by omega), updated.outside p (by omega)]

end RegScript.RVPagedMatch
