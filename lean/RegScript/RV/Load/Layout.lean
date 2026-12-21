import RegScript.RV.Load.Count

namespace RegScript.RVReadLiterals
open RV64

/-- Disjoint live storage through the literal count and payload checks. -/
structure Layout (r : Registers) (f src left : Nat) : Prop where
  room : f+640 < 2^64
  stack : r 2 = f+640
  record : r 11+16 ≤ 2^64
  lit : r 13+16 ≤ 2^64
  stable : r 11+16 ≤ f ∨ f+640 ≤ r 11
  backed : src+left ≤ f ∨ f+640 ≤ src
  apart : r 13+16 ≤ f ∨ f+640 ≤ r 13
  source : src+left ≤ r 11 ∨ r 11+16 ≤ src
  sourceLit : src+left ≤ r 13 ∨ r 13+16 ≤ src
  records : r 11+16 ≤ r 13 ∨ r 13+16 ≤ r 11
  endPtr : src+left < 2^64
  ret : ReturnAddress code.length (r 1)
  fits : ∀ i, r i < 2^64

def initialMemory (r : Registers) (m : RAM) (f kind : Nat) :=
  storeLE (applyStores (Spill.saves r f spills) m) 4 (r 13+8) kind

theorem Layout.byte {r : Registers} {m : RAM} {f src left : Nat}
    (layout : Layout r f src left) (kind p : Nat) (lo : src ≤ p) (hi : p < src+left) :
    initialMemory r m f kind p = m p := by
  have separate := layout.sourceLit
  have backed := layout.backed
  unfold initialMemory
  rw [store_outside _ _ _ _ _ (by omega)]
  apply Spill.untouched_byte (fields := spills)
  intro x hx
  have valid : ∀ x ∈ spills, x.2+8 ≤ 640 := by decide +kernel
  have := valid x hx
  omega

theorem Layout.header {r : Registers} {m : RAM} {f src left width : Nat}
    (layout : Layout r f src left) (kind : Nat) (enough : width ≤ left) :
    readLE (initialMemory r m f kind) width src = readLE m width src := by
  exact read_same _ _ fun p lo hi => layout.byte kind p lo (by omega)

theorem read_other (m : RAM) (n a v size p : Nat)
    (away : p+size ≤ a ∨ a+n ≤ p) :
    readLE (storeLE m n a v) size p = readLE m size p :=
  read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)

end RegScript.RVReadLiterals
