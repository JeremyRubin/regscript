import RegScript.CSource.Physical.ReadDefined

/-! Place allocation-relative pointers in a flat 64-bit byte memory.
Use exact natural-number arithmetic and prove representability before
narrowing. Bounds always refer to the original allocation. -/
namespace RegScript.CSource.CellWrite

abbrev FlatMemory := Nat → UInt8

structure Placement (capacity : Nat → Nat) where
  base : Nat → Nat
  nonnull : ∀ b, 0 < base b
  fits : ∀ b, base b + capacity b < 2^64
  separate : ∀ i j, i ≠ j → 0 < capacity i → 0 < capacity j →
    base i + capacity i ≤ base j ∨ base j + capacity j ≤ base i

namespace Placement
variable {cap : Nat → Nat} (l : Placement cap)

def addr (p : Pointer) := l.base p.block + p.offset

/-- One-past addresses can be formed, including at the end of the
highest allocation. No addition or conversion to uint64_t wraps. -/
theorem add (p : Pointer) (n : Nat) (within : p.offset + n ≤ cap p.block) :
    0 < l.addr (p.add n) ∧ l.addr (p.add n) < 2^64 ∧
    ((l.addr p).toUInt64 + n.toUInt64).toNat = l.addr (p.add n) := by
  have := l.nonnull p.block
  have := l.fits p.block
  simp only [addr,Pointer.add,← Nat.add_assoc,← UInt64.ofNat_add]
  exact ⟨by omega,by omega,Nat.mod_eq_of_lt (by omega)⟩

theorem injective {p q : Pointer} (hp : p.offset < cap p.block)
    (hq : q.offset < cap q.block) (same : l.addr p = l.addr q) : p = q := by
  unfold addr at same
  have block : p.block = q.block := by
    by_cases diff : p.block = q.block
    · exact diff
    have := l.separate _ _ diff (by omega) (by omega)
    omega
  rw [block] at same
  have off := Nat.add_left_cancel same
  cases p; cases q
  congr

/-- The numeric address alone cannot say whether a byte is accessible.
Keep the allocation identity through the bounds check. -/
def load (ram : FlatMemory) (p : Option Pointer) : Option UInt8 := do
  let q ← p
  guard (l.addr q < l.base q.block + cap q.block)
  return ram (l.addr q)

theorem adjacent (ram : FlatMemory) {i j : Nat}
    (touch : l.base i + cap i = l.base j) (live : 0 < cap j) :
    let last := Pointer.mk i (cap i)
    let first := Pointer.mk j 0
    l.addr last = l.addr first ∧ l.load ram (some last) = none ∧
      l.load ram (some first) = some (ram (l.base j)) := by
  simp [load,addr,guard,failure,touch,live]

end Placement

/-- Only live bytes constrain the flat image. Other addresses may hold
unrelated data, and adjacent objects need no intervening padding. -/
def Represents (m : Memory σ) (l : Placement m.capacity) (ram : FlatMemory) : Prop :=
  ∀ p : Pointer, p.offset < m.capacity p.block → ram (l.addr p) = m.byte p

namespace Represents
variable {m : Memory σ} {l : Placement m.capacity} {ram : FlatMemory}

theorem exists_image (m : Memory σ) (l : Placement m.capacity) :
    ∃ ram, Represents m l ram := by
  classical
  let resident (a : Nat) (p : Pointer) := p.offset < m.capacity p.block ∧ l.addr p = a
  refine ⟨fun a => if h : ∃ p, resident a p then m.byte h.choose else 0, ?_⟩
  intro p live
  have h : ∃ q, resident (l.addr p) q := ⟨p, live, rfl⟩
  simp only [dif_pos h]
  exact congrArg m.byte (l.injective h.choose_spec.1 live h.choose_spec.2)

theorem load (image : Represents m l ram) (p : Option Pointer) :
    l.load ram p = m.load p := by
  cases p with
  | none => rfl
  | some q =>
    have ok : l.addr q < l.base q.block + m.capacity q.block ↔ q.offset < m.capacity q.block := by
      simp [Placement.addr]
    by_cases inside : q.offset < m.capacity q.block
    · simp [Placement.load,Memory.load,guard,ok,inside,image q inside]
    · simp [Placement.load,Memory.load,guard,ok,inside,failure]

theorem read (image : Represents m l ram) (s : Span) :
    (List.range s.len).mapM (fun i => l.load ram (s.data.map (·.add i))) = s.read m := by
  simp only [image.load,Span.read]

/-- Snapshot the source. This numeric operation has no access to block
identities and must handle overlap using only the addresses. -/
def move (ram : FlatMemory) (dst src n : Nat) : FlatMemory := fun a =>
  if dst ≤ a ∧ a < dst + n then ram (src + (a - dst)) else ram a

theorem move_outside (ram : FlatMemory) (dst src n a : Nat)
    (away : a < dst ∨ dst + n ≤ a) : move ram dst src n a = ram a :=
  if_neg (by omega)

/-- For every choice of disjoint bases the flat copy agrees with
allocation-relative memmove at every live byte of every allocation. -/
theorem memmove_image (image : Represents m l ram) {dst src : Pointer} {n : Nat}
    (write : dst.offset + n ≤ m.capacity dst.block)
    (readable : src.offset + n ≤ m.capacity src.block) :
    Represents {m with byte := memmove m.byte dst src n} l
      (move ram (l.addr dst) (l.addr src) n) := by
  intro p live
  change p.offset < m.capacity p.block at live
  suffices eq : move ram (l.addr dst) (l.addr src) n (l.addr p) =
      memmove m.byte dst src n p from eq
  unfold move memmove
  by_cases inside : l.addr dst ≤ l.addr p ∧ l.addr p < l.addr dst + n
  · rw [if_pos inside]
    let i := l.addr p - l.addr dst
    have small : i < n := by unfold i; omega
    have hit : p = dst.add i := l.injective live
      (by simp only [Pointer.add]; omega) (by
        have : l.addr p = l.addr dst + i := by dsimp [i]; omega
        simpa [Placement.addr,Pointer.add,Nat.add_assoc] using this)
    rw [hit]
    simp only [Pointer.add,Placement.addr,Nat.add_assoc,Nat.add_sub_cancel_left,
      Nat.le_add_right,Nat.add_lt_add_iff_left,small,and_self,↓reduceIte]
    rw [← Nat.add_assoc (l.base dst.block), Nat.add_sub_cancel_left]
    exact image (src.add i) (by simp only [Pointer.add]; omega)
  · rw [if_neg inside,if_neg]
    · exact image p live
    · rintro ⟨same,lo,hi⟩
      apply inside
      simp only [Placement.addr,same]
      omega

/-- The imported inline register writer agrees with a numeric snapshot
copy at arbitrary bases, even when the input overlaps this register.
Length words are modeled separately from the byte memory. -/
theorem write_cell (f : ResidentRegisters.File) {l : Placement f.memory.capacity}
    (image : Represents f.memory l ram) (r : Register) (src : Pointer) (n : Nat)
    (live : src.offset + n ≤ f.memory.capacity src.block) (short : n ≤ 520) :
    let v := Span.mk (some src) n
    let dst := ResidentRegisters.layout.ptr r.val
    let next := (f.put r v short).memory
    call ResidentRegisters.providers ResidentRegisters.layout f.memory r.val v = some (true,next) ∧
      Represents next l (move ram (l.addr dst) (l.addr src) n) := by
  intro v dst next
  have write : dst.offset + n ≤ f.memory.capacity dst.block := by
    simp only [dst,ResidentRegisters.address]
    have := f.backed
    have := r.isLt
    omega
  exact ⟨(f.put_source _ r v live short {registers := f.view} rfl).1,
    image.memmove_image write live⟩

end Represents
end RegScript.CSource.CellWrite
