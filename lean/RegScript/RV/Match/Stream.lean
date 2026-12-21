import RegScript.RV.Match.Dispatch
import RegScript.RV.Match.Wire

namespace RegScript.RVPagedMatch
open RV64 Zstd

/-- The byte after the last complete page. Only the declared end of
the output completes a short page. -/
def frontier (size pos : Nat) := if pos = size then pos else pos/2048*2048

set_option maxRecDepth 8192 in
private theorem append_pages (ctx size first count : Nat) (bytes : RAM)
    (low : first*2048 ≤ size) (fits : first+count ≤ (size+2047)/2048) :
    (List.range (first*2048)).map bytes ++
      ((List.range' first count).map (pageData ctx size bytes)).flatMap Delivery.bytes =
      (List.range (min size ((first+count)*2048))).map bytes := by
  induction count with
  | zero => simp [Nat.min_eq_right low]
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.flatMap_append, ← List.append_assoc,
      ih (by omega), Nat.min_eq_right (show (first+n)*2048 ≤ size by omega),
      show min size ((first+(n+1))*2048) =
        (first+n)*2048 + min 2048 (size-(first+n)*2048) by omega,
      List.range_add, List.map_append, List.map_map, List.map_singleton, List.flatMap_singleton]
    rfl

/-- Appending a match's deliveries advances the observation stream
exactly to its new frontier. The physical buffer may reuse any slots. -/
theorem stream_append {visitor size start stop ctx : Nat} (slot : Nat → Nat)
    (initial before after : RAM) (enabled : visitor ≠ 0)
    (monotone : start ≤ stop) (cap : stop ≤ size) (same : ∀ i < start, before i = after i) :
    Physical.observed slot initial before (frontier size start) ++
      ((reported visitor size start stop).map (pageData ctx size after)).flatMap Delivery.bytes =
      Physical.observed slot initial after (frontier size stop) := by
  rw [Physical.observed_eq, Physical.observed_eq]
  have prior : (List.range (frontier size start)).map before =
      (List.range (frontier size start)).map after := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range, frontier] at hi
    exact same i (by split at hi <;> omega)
  rw [prior]
  by_cases idle : start = stop
  · simp [idle, reported]
  let count := stop/2048 +
    (if start < stop ∧ stop = size ∧ stop%2048 ≠ 0 then 1 else 0) - start/2048
  have fits : start/2048+count ≤ (size+2047)/2048 := by
    unfold count
    split <;> omega
  have endPos : frontier size stop = min size ((start/2048+count)*2048) := by
    unfold frontier count
    split <;> split <;> omega
  rw [endPos, frontier, if_neg (by omega), reported, if_neg enabled]
  exact append_pages ctx size (start/2048) count after (by omega) fits

end RegScript.RVPagedMatch
