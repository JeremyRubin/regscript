import RegScript.RV.Load.Dispatch
import RegScript.RV.Load.Flat

namespace RegScript.RVReadLiterals
open RV64

variable {r : Registers} {m after : RAM} {f src n : Nat}

/-- Storage that can change across a complete literal load. -/
def LoaderWrites (r : Registers) (f : Nat) (m after : RAM) :=
  ∀ p, (p < f ∨ f+640 ≤ p) → (p < r 13 ∨ r 13+92 ≤ p) →
    (p < r 11 ∨ r 11+16 ≤ p) → after p = m p

private theorem stack_same {p : Nat} (stack : p < f ∨ f+640 ≤ p) :
    applyStores (Spill.saves r f spills) m p = m p := by
  apply Spill.untouched_byte (fields := spills)
  intro x hx
  have valid : ∀ x ∈ spills, x.2+8 ≤ 640 := by decide +kernel
  have := valid x hx
  omega

theorem flat_writes (kind width count : Nat) :
    LoaderWrites r f m (flatMemory r m f src n kind width count) := by
  intro p stack lit reader
  unfold flatMemory payload consume initialMemory
  repeat' split
  all_goals
    repeat' rw [store_outside _ _ _ _ _ (by omega)]
    exact stack_same stack

theorem payload_writes (bytes count size : Nat)
    (same : ∀ p, p < r 13+16 ∨ r 13+92 ≤ p →
      after p = payloadMemory r m f src n 3 bytes count size p) :
    LoaderWrites r f m after := by
  intro p stack lit reader
  rw [same p (by omega)]
  unfold payloadMemory countedMemory consume initialMemory
  repeat' rw [store_outside _ _ _ _ _ (by omega)]
  exact stack_same stack

end RegScript.RVReadLiterals
