import RegScript.RV.Load.Flat

namespace RegScript.RVReadLiterals
open RV64

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Successful loading installs a pointer and two 32-bit fields, advances
both reader fields past the payload and preserves the input bytes. -/
theorem flat_fields {r : Registers} {m : RAM} {f src left kind width count : Nat}
    (layout : Layout r f src left) (raw : kind ≤ 1)
    (small : count < 256^4) (limit : count ≤ r 12)
    (enough : width + (if kind = 0 then count else 1) ≤ left) :
    let n := if kind = 0 then count else 1
    let after := flatMemory r m f src left kind width count
    readLE after 8 (r 13) = src+width ∧
    readLE after 4 (r 13+8) = kind ∧
    readLE after 4 (r 13+12) = count ∧
    readLE after 8 (r 11) = src+(width+n) ∧
    readLE after 8 (r 11+8) = left-(width+n) ∧
    ∀ i < left, after (src+i) = m (src+i) := by
  intro n after
  have records := layout.records
  have endPtr := layout.endPtr
  have fit : n ≤ left-width := by omega
  unfold after flatMemory payload consume
  rw [if_pos limit, if_pos fit]
  refine ⟨read_store _ _ _ _ (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · iterate 6 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 3 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ small
  · rw [← Nat.add_assoc]
    iterate 2 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · rw [← Nat.sub_sub]
    rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · intro i hi
    have source := layout.source
    have separate := layout.sourceLit
    repeat' rw [store_outside _ _ _ _ _ (by omega)]
    exact layout.byte kind _ (by omega) (by omega)

end RegScript.RVReadLiterals
