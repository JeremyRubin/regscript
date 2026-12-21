import RegScript.ZstdReplayCopy
import RegScript.ZstdCopy

/-! A physical match piece repeats the logical source period in one
contiguous destination span. Only the seed needs the source page. -/
namespace RegScript.Zstd.Physical

open FourHNative (Memory copyBytes)

/-- After each copy the destination contains a prefix of the repeated
pattern. Every other address retains its original physical byte. -/
def filled (m bytes : Memory) (pos dist dst count : Nat) : Memory := fun i =>
  if dst ≤ i ∧ i < dst + count then bytes (pos-dist + (i-dst)%dist) else m i

theorem copy_prefix (m bytes : Memory) {pos dist src dst width : Nat}
    (short : width ≤ dist) (source : ∀ i < width, m (src+i) = bytes (pos-dist+i)) :
    copyBytes m src dst width = filled m bytes pos dist dst width := by
  funext i
  simp only [copyBytes, filled]
  split
  · rw [Nat.mod_eq_of_lt (by omega : i-dst < dist)]
    exact source _ (by omega)
  · rfl

/-- Two fixed-width writes cover a short piece even if they overlap. -/
theorem copy_ends (m bytes : Memory) {pos dist src dst n w : Nat}
    (short : n ≤ dist) (apart : src+n ≤ dst ∨ dst+n ≤ src) (fits : w ≤ n) (cover : n ≤ 2*w)
    (source : ∀ i < n, m (src+i) = bytes (pos-dist+i)) :
    copyBytes (copyBytes m src dst w) (src+(n-w)) (dst+(n-w)) w =
      filled m bytes pos dist dst n :=
  (ZstdCopy.ends_eq m apart fits cover).trans (copy_prefix m bytes short source)

/-- Once a whole number of periods is present, the next disjoint
copy uses only the prefix already written to the destination. -/
theorem copy_extend (m bytes : Memory) {pos dist dst done chunk : Nat}
    (period : dist ∣ done) (short : chunk ≤ done) :
    copyBytes (filled m bytes pos dist dst done) dst (dst+done) chunk =
      filled m bytes pos dist dst (done+chunk) := by
  funext i
  simp only [copyBytes, filled]
  by_cases hit : dst+done ≤ i ∧ i < dst+done+chunk
  · rw [if_pos hit, if_pos (by omega), if_pos (by omega)]
    rw [show i-dst = i-(dst+done)+done by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd period]
    simp
  · rw [if_neg hit]
    split <;> split <;> first | rfl | omega

/-- The logical match and physical copy agree on every RAM address,
including untouched parts of a reused slot. -/
theorem replay_piece (slot : Nat → Nat) (initial bytes : Memory) {pos dist n : Nat}
    (positive : 0 < dist) (backed : dist ≤ pos) (inside : pos%2048+n ≤ 2048) (i : Nat) :
    replay slot initial (ZstdCopy.copy bytes pos dist n) (pos+n) i =
      if address slot pos ≤ i ∧ i < address slot pos + n then
        bytes (pos-dist + (i-address slot pos)%dist)
      else replay slot initial bytes pos i := by
  rw [ZstdCopy.copy_eq bytes pos dist n positive backed,
    FourHNative.copy_effect bytes pos dist n positive]
  change replay slot initial (filled bytes bytes pos dist pos n) (pos+n) i = _
  have same : ∀ j < pos, filled bytes bytes pos dist pos n j = bytes j := by
    intro j hj
    rw [filled, if_neg (by omega)]
  rw [replay_append slot initial _ inside, replay_congr slot initial same]
  split
  · rw [filled, if_pos (by omega), Nat.add_sub_cancel_left]
  · rfl

/-- A physical buffer at any base address continues to represent the
logical replay after the destination span has been filled. -/
theorem filled_replay (slot : Nat → Nat) (initial bytes m : Memory)
    {base capacity pos dist n : Nat} (positive : 0 < dist) (valid : dist ≤ pos)
    (inside : pos%2048+n ≤ 2048)
    (buffer : ∀ i < capacity, m (base+i) = replay slot initial bytes pos i) :
    ∀ i < capacity, filled m bytes pos dist (base+address slot pos) n (base+i) =
      replay slot initial (ZstdCopy.copy bytes pos dist n) (pos+n) i := by
  intro i hi
  rw [filled, buffer i hi, replay_piece slot initial bytes positive valid inside]
  simp only [Nat.add_assoc, Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left,
    Nat.add_sub_add_left]

end RegScript.Zstd.Physical
