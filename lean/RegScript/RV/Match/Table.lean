import RegScript.RV.Match.Mark
import RegScript.ZstdPlan

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open ZstdMatch (pieceLength)

/-- Compare every entry to the planner, starting with the halfwords
supplied by the caller. A rejected match counts only completed bytes. -/
def TableEffect (h : Prefix) (last pos dist len : Nat) (before after : RAM) : Prop :=
  last ≠ 0 → ∀ src, src*2048 < h.size →
    readLE after 2 (last+2*src) =
      Native.stores src (readLE before 2 (last+2*src)) pos dist len

namespace TableEffect
variable {r : Registers} {h : Prefix} {f out base start last pos dist len : Nat}
  {before after ram : RAM}

theorem empty : TableEffect h last pos dist 0 before before := by
  intro _ src _
  rw [Native.stores, dif_neg (by decide)]

theorem saved (layout : Layout r h f out base start last)
    (effect : TableEffect h last pos dist len (applyStores (saves r f) before) after) :
    TableEffect h last pos dist len before after := by
  intro enabled src bound
  rw [effect enabled src bound, table_saved layout enabled bound]

theorem installed {cursor : Nat} (layout : Layout r h f out base start last)
    (effect : TableEffect h last pos dist len before ram)
    (update : RVDestination.post ram after (schedule h) out base cursor) :
    TableEffect h last pos dist len before after := by
  intro enabled src bound
  have away := (layout.table src bound).2.1 enabled
  refine Eq.trans ?_ (effect enabled src bound)
  exact read_same _ _ fun p _ _ => update.outside p (by omega)

/-- A shorter suffix after rejection leaves the leading fragment's
cut at the same boundary. -/
theorem prepend {n total : Nat}
    (step : last ≠ 0 → ∀ src, src*2048 < h.size →
      readLE ram 2 (last+2*src) =
        if (pos-dist)/2048 = src then pos/2048 else readLE before 2 (last+2*src))
    (size : n = pieceLength pos dist len) (positive : 0 < n)
    (lo : n ≤ total) (hi : total ≤ len)
    (tail : TableEffect h last (pos+n) dist (total-n) ram after) :
    TableEffect h last pos dist total before after := by
  intro enabled src bound
  have clip : pieceLength pos dist total = n := by
    unfold pieceLength at size ⊢
    omega
  rw [Native.stores, dif_pos (by omega), clip, tail enabled src bound, step enabled src bound]

end TableEffect
end RegScript.RVPagedMatch
