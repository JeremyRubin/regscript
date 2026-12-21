import RegScript.RV.Match.Memory
import RegScript.RV.Match.Fragment

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (Initial post)

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def markUse (mem : RAM) (last pos dist : Nat) :=
  if last = 0 then mem else storeLE mem 2 (last + 2*((pos-dist)/2048)) (pos/2048)

/-- The optional halfword store precedes the base-pointer reload.
The remainder of the output record has already been updated by the
destination selector. -/
theorem fragment_fields {out base pos dist last : Nat} {after : RAM}
    (apart : last ≠ 0 → last + 2*((pos-dist)/2048) + 2 ≤ out ∨
      out+184 ≤ last + 2*((pos-dist)/2048))
    (ptr : readLE after 8 (out+176) = last) (original : readLE after 8 out = base) :
    consistent (fragmentEvents out base last pos dist) after ∧
      applyStores (fragmentEvents out base last pos dist) after = markUse after last pos dist := by
  by_cases disabled : last = 0
  · simp [fragmentEvents, disabled, consistent, applyStores, markUse, ptr, original]
  · have clear := apart disabled
    have load : readLE (storeLE after 2 (last + 2*((pos-dist)/2048)) (pos/2048)) 8 out = base :=
      (read_same _ _ (fun _ _ _ => store_outside _ _ _ _ _ (by omega))).trans original
    simp [fragmentEvents, disabled, consistent, applyStores, markUse, ptr, load]

theorem fragment_memory {r : Registers} {out base f start pos dist last : Nat}
    {mem after : RAM} {tape : ByteArray}
    (output : f+112 ≤ out ∨ out+184 ≤ f)
    (apart : last ≠ 0 → last + 2*((pos-dist)/2048) + 2 ≤ out ∨
      out+184 ≤ last + 2*((pos-dist)/2048))
    (init : Initial mem tape out base start pos) (pointer : readLE mem 8 (out+176) = last)
    (updated : post (applyStores (saves r f) mem) after tape out base pos) :
    consistent (fragmentEvents out base last pos dist) after ∧
      applyStores (fragmentEvents out base last pos dist) after = markUse after last pos dist := by
  have same (p : Nat) (away : out ≤ p ∧ p < out+8 ∨ out+176 ≤ p ∧ p < out+184) :
      after p = mem p :=
    (updated.outside p (by omega)).trans (saves_outside r f mem p (by omega))
  have ptr : readLE after 8 (out+176) = last :=
    (read_same _ _ (fun j lo hi => same j (by omega))).trans pointer
  have original : readLE after 8 out = base :=
    (read_same _ _ (fun j lo hi => same j (by omega))).trans init.buffer
  exact fragment_fields apart ptr original

end RegScript.RVPagedMatch
