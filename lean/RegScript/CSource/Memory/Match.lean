import RegScript.CSource.Memory.Placement
import RegScript.ZstdCopy

namespace RegScript.ZstdCopy
open CSource.CellWrite (Pointer Placement FlatMemory)

variable {cap : Nat → Nat}

/-- Form dst, dst + length and only then subtract distance. The base
may denote the current page or the start of the resident output.
The check on distance applies to this prefix, even if an earlier
allocation happens to occupy the preceding addresses. -/
theorem match_addresses (l : Placement cap) (base : Pointer) (here length distance n : Nat)
    (room : base.offset + here + length + n ≤ cap base.block)
    (history : distance ≤ here + length) :
    let dst := base.add here
    let pos := dst.add length
    let src := base.add (here + length - distance)
    ((l.addr base).toUInt64 + here.toUInt64).toNat = l.addr dst ∧
    ((l.addr dst).toUInt64 + length.toUInt64).toNat = l.addr pos ∧
    (l.addr pos - distance) = l.addr src ∧ l.addr src + distance = l.addr pos ∧
    l.addr pos + n < 2^64 := by
  have first := l.add base here (by omega)
  have next := l.add (base.add here) length (by simp only [Pointer.add]; omega)
  refine ⟨first.2.2,next.2.2,?_⟩
  have := l.fits base.block
  simp only [Pointer.add,Placement.addr]
  omega

/-- Effect of the generated copy schedule in flat memory. An overlapping
match repeats the initialized history at the given distance. -/
theorem match_effect (m : FlatMemory) (pos distance n a : Nat)
    (positive : 0 < distance) (history : distance ≤ pos) :
    copy m pos distance n a =
      if pos ≤ a ∧ a < pos + n
        then m (pos - distance + (a - pos) % distance)
        else m a := by
  rw [copy_eq m _ _ _ positive history,FourHNative.copy_effect m _ _ _ positive]
  rfl

/-- Equal initialized prefixes suffice. Neither output needs to agree
with the other in the destination or elsewhere in memory. -/
theorem match_relocated {cap' : Nat → Nat} (a : Placement cap) (b : Placement cap')
    (p q : Pointer) (x y : FlatMemory) (used distance n : Nat)
    (left : p.offset + used + n ≤ cap p.block) (right : q.offset + used + n ≤ cap' q.block)
    (positive : 0 < distance) (history : distance ≤ used)
    (equal : ∀ i < used, x (a.addr p + i) = y (b.addr q + i)) :
    let start := a.addr p + used
    let other := b.addr q + used
    start + n < 2^64 ∧ other + n < 2^64 ∧
    ∀ i < used + n, copy x start distance n (a.addr p + i) =
      copy y other distance n (b.addr q + i) := by
  intro start other
  have limit (c : Nat → Nat) (l : Placement c) (r : Pointer)
      (ok : r.offset + used + n ≤ c r.block) : l.addr r + used + n < 2^64 := by
    have := l.fits r.block
    unfold Placement.addr
    omega
  refine ⟨limit _ a p left,limit _ b q right,?_⟩
  intro i hi
  rw [match_effect x _ _ _ _ positive (by dsimp [start]; omega),
    match_effect y _ _ _ _ positive (by dsimp [other]; omega)]
  by_cases prior : i < used
  · rw [if_neg (by dsimp [start]; omega),if_neg (by dsimp [other]; omega)]
    exact equal i prior
  · rw [if_pos (by dsimp [start]; omega),if_pos (by dsimp [other]; omega)]
    have bound := Nat.mod_lt (i-used) positive
    have index (z : Nat) : z + used - distance + (z+i-(z+used))%distance =
        z + (used-distance + (i-used)%distance) := by
      rw [Nat.add_sub_add_left]
      omega
    rw [index,index]
    exact equal _ (by omega)

end RegScript.ZstdCopy
