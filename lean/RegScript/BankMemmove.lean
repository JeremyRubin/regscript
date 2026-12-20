import RegScript.BankIsolation
import RegScript.CSourceWrite

namespace RegScript.CSource.BankMemmove
open BankStorage DeclaredBanks CellWrite

abbrev Memory := Pointer → UInt8

def arena (m : Memory) (origin : Pointer) : Arena := fun k => m (origin.add k)

def payloadStart (s : Shape) : Nat := if s.stride = s.width then 0 else DeclaredBanks.codec.header

private def store (m : Memory) (dst : Pointer) (v : UInt8) : Memory :=
  fun p => if p = dst then v else m p

/-- These stores precede the memmove, so its input must be sampled after
both bytes have been written. -/
def header (m : Memory) (dst : Pointer) (s : Shape) (len : Nat) : Memory :=
  if s.stride = s.width then m else
    store (store m (dst.add DeclaredBanks.codec.lo) len.toUInt8)
      (dst.add DeclaredBanks.codec.hi) (len >>> DeclaredBanks.codec.bits).toUInt8

def copy (m : Memory) (dst : Pointer) (s : Shape) (src : Pointer) (len : Nat) : Memory :=
  let h := header m dst s len
  if len = 0 then h else memmove h (dst.add (payloadStart s)) src len

/-- Even where the arena shares the backing allocation with the source,
only the two overwritten header bytes have to avoid the source payload. -/
def Safe (src : Pointer) (len : Nat) (dst : Pointer) : Prop :=
  ∀ j < len, src.block ≠ dst.block ∨ src.offset+j < dst.offset ∨ dst.offset+2 ≤ src.offset+j

theorem separate_allocation (src dst : Pointer) (len : Nat) (h : src.block ≠ dst.block) :
    Safe src len dst := fun _ _ => Or.inl h

theorem before (src dst : Pointer) (len : Nat) (h : src.offset+len ≤ dst.offset) :
    Safe src len dst := by intro j hj; right; left; omega

private theorem header_byte (m : Memory) (s : Shape) (dst src : Pointer) (n j : Nat)
    (safe : s.isVariable = true → Safe src n dst) (hj : j < n) :
    header m dst s n (src.add j) = m (src.add j) := by
  cases var : s.isVariable with
  | false => simp [header, Shape.stride, var]
  | true =>
    have ok := safe var j hj
    have other (k : Nat) (hk : k < 2) : src.add j ≠ dst.add k := by
      intro hit
      have b := congrArg Pointer.block hit
      have p := congrArg Pointer.offset hit
      simp only [Pointer.add] at b p
      rcases ok with away | left | right <;> omega
    simp [header, Shape.stride, var, DeclaredBanks.codec_eq, DeclaredBanks.format, store, other 0 (by decide), other 1 (by decide)]

private theorem copy_memmove (m : Memory) (s : Shape) (dst src : Pointer) (n : Nat) :
    copy m dst s src n = memmove (header m dst s n) (dst.add (payloadStart s)) src n := by
  by_cases z : n = 0
  · subst n; funext p
    simp only [copy, ↓reduceIte, memmove, Nat.add_zero]
    rw [if_neg (by omega)]
  · simp [copy, z]

private theorem read_at (m : Memory) (p : Pointer) (n i : Nat) (hi : i < n) :
    (readBytes m p n)[i]? = some (m (p.add i)) := by simp [readBytes,hi]

private theorem header_at (m : Memory) (dst origin : Pointer) (base n a : Nat) (s : Shape)
    (hd : dst = origin.add base) :
    header m dst s n (origin.add a) =
      (if s.isVariable ∧ a = base then n.toUInt8
       else if s.isVariable ∧ a = base+1 then (n >>> 8).toUInt8 else m (origin.add a)) := by
  subst dst
  have eq (k : Nat) : origin.add a = (origin.add base).add k ↔ a = base+k := by
    simp [Pointer.add, Nat.add_assoc]
  cases var : s.isVariable with
  | false => simp [header, Shape.stride, var]
  | true =>
    have dynamic : s.stride ≠ s.width := by simp [Shape.stride,var]
    rw [header, if_neg dynamic]
    simp only [DeclaredBanks.codec_eq, DeclaredBanks.format, store, eq, Nat.add_zero]
    by_cases lo : a = base <;> by_cases hi : a = base+1 <;> simp_all

private theorem move_at (m : Memory) (origin src : Pointer) (base start n a : Nat) :
    arena (memmove m ((origin.add base).add start) src n) origin a =
      (if base+start ≤ a ∧ a < base+start+n then m (src.add (a-(base+start)))
       else m (origin.add a)) := by
  have sub : origin.offset+a-(origin.offset+base+start) = a-(base+start) := by omega
  have within : origin.offset+base+start ≤ origin.offset+a ∧ origin.offset+a < origin.offset+base+start+n ↔
      base+start ≤ a ∧ a < base+start+n := by omega
  simp [arena, memmove, Pointer.add, within, sub]

/-- Byte-for-byte observation of the real bound-checked destination. The
source can be the destination payload itself or any overlapping slice.
The zero-length case evaluates no payload load or move. -/
theorem copy_eq (m : Memory) (origin src : Pointer) (offset index : Nat) (s : Shape) (n : Nat)
    (fits : n ≤ s.width)
    (safe : s.isVariable = true → Safe src n (origin.add (slotBase offset s.stride index))) :
    let dst := origin.add (slotBase offset s.stride index)
    let old := project (arena m origin) offset s.stride index
    arena (copy m dst s src n) origin =
      replaceSlot (arena m origin) offset s.stride index (DeclaredBanks.put s old (readBytes m src n)) := by
  let base := slotBase offset s.stride index
  let dst := origin.add base
  let v := readBytes m src n
  have len : v.length = n := by simp [v, readBytes]
  have old (k : Nat) (h : k < s.stride) :
      project (arena m origin) offset s.stride index k = m (origin.add (base+k)) := if_pos h
  have at_byte (j : Nat) (hj : j < n) : v[j]? = some (m (src.add j)) := read_at _ _ _ _ hj
  have past (j : Nat) (hj : n ≤ j) : v[j]? = none := List.getElem?_eq_none (by omega)
  change arena (copy m dst s src n) origin = replaceSlot _ _ _ _ (DeclaredBanks.put s _ v)
  rw [copy_memmove, DeclaredBanks.put_eq]
  funext a
  rw [move_at]
  have p := header_at m dst origin base n a s rfl
  by_cases live : base ≤ a ∧ a < base+s.stride
  · let k := a-base
    have inside : k < s.stride := by dsimp [k]; omega
    have addr : base+k = a := by dsimp [k]; omega
    rw [replaceSlot, if_pos live]
    change _ = writeValue s (project (arena m origin) offset s.stride index) v k
    have oldAt := old k inside
    rw [addr] at oldAt
    cases var : s.isVariable with
    | false =>
      have start : payloadStart s = 0 := by simp [payloadStart, Shape.stride,var]
      by_cases data : k < n
      · have srcAt := header_byte m s dst src n k safe data
        rw [start, Nat.add_zero, if_pos (by omega)]
        simpa [writeValue, var, at_byte k data] using srcAt
      · simp only [start, Nat.add_zero]
        rw [if_neg (by dsimp [k] at data; omega)]
        simpa [writeValue, var, past k (by omega), oldAt] using p
    | true =>
      have start : payloadStart s = 2 := by simp [payloadStart, Shape.stride,var, DeclaredBanks.codec_eq, DeclaredBanks.format]
      have stride : s.stride = s.width+2 := by simp [Shape.stride,var]
      by_cases data : 2 ≤ k ∧ k-2 < n
      · have srcAt := header_byte m s dst src n (k-2) safe data.2
        simp only [start]
        rw [if_pos (by dsimp [k] at data; omega)]
        have sub : a - (base + 2) = k-2 := by omega
        simpa [sub, writeValue, var, show k ≠ 0 by omega, show k ≠ 1 by omega, at_byte _ data.2] using srcAt
      · simp only [start]
        rw [if_neg (by dsimp [k] at data; omega)]
        by_cases lo : k = 0
        · have z : a = base := by omega
          simpa [writeValue, var, z, lo, len] using p
        by_cases hi : k = 1
        · have one : a = base+1 := by omega
          simpa [writeValue, var, one, hi, len, Nat.shiftRight_eq_div_pow] using p
        have no0 : a ≠ base := by omega
        have no1 : a ≠ base+1 := by omega
        simpa [writeValue, var, lo, hi, no0, no1, past (k-2) (by omega), oldAt] using p
  · rw [replaceSlot, if_neg live]
    change _ = m (origin.add a)
    cases var : s.isVariable with
    | false =>
      have start : payloadStart s = 0 := by simp [payloadStart, Shape.stride,var]
      have stride : s.stride = s.width := by simp [Shape.stride,var]
      simp only [start, Nat.add_zero]
      rw [if_neg (by omega)]
      simpa [var] using p
    | true =>
      have start : payloadStart s = 2 := by simp [payloadStart, Shape.stride,var, DeclaredBanks.codec_eq, DeclaredBanks.format]
      have stride : s.stride = s.width+2 := by simp [Shape.stride,var]
      simp only [start]
      rw [if_neg (by omega)]
      simpa [var, show a ≠ base by omega, show a ≠ base+1 by omega] using p

theorem other_block_unchanged (m : Memory) (dst src p : Pointer) (s : Shape) (n : Nat)
    (apart : p.block ≠ dst.block) : copy m dst s src n p = m p := by
  rw [copy_memmove]
  have away (j : Nat) : p ≠ dst.add j := by
    intro h
    have blocks := congrArg Pointer.block h
    exact apart blocks
  rw [memmove, if_neg (fun h => apart h.1)]
  unfold header
  split <;> simp [store, away]

/-- In the resident allocation the cursor scratch follows the fifteen
named cells, and all arena addresses follow that scratch. -/
theorem register_safe (l : Layout) (r : Register) (n cursor offset : Nat)
    (fits : n ≤ l.width) :
    Safe (l.ptr r.val) n ((l.payload.add (15*l.width+cursor)).add offset) := by
  apply before
  have resident : l.resident r.val := Layout.resident_iff.mpr (Or.inl r.isLt)
  have lim := Nat.mul_le_mul_right l.width (show r.val+1 ≤ 15 from r.isLt)
  rw [Nat.add_mul, Nat.one_mul] at lim
  have wrapped := Nat.mod_le (r.val*l.width) (2^32)
  simp only [Layout.ptr, resident, ↓reduceIte, Layout.inlinePtr, Pointer.add]
  omega

private theorem start_width (s : Shape) : payloadStart s + s.width = s.stride := by
  cases h : s.isVariable <;> simp [payloadStart, Shape.stride,h,DeclaredBanks.codec_eq, DeclaredBanks.format,Nat.add_comm]

/-- The source may be the very same physical slot that WRITE replaces in
a full ring. Its payload begins after both length bytes. -/
theorem same_bank_safe (origin : Pointer) (offset fromSlot destSlot n : Nat) (s : Shape)
    (fits : n ≤ s.width) (var : s.isVariable = true) :
    Safe ((origin.add (slotBase offset s.stride fromSlot)).add (payloadStart s)) n
      (origin.add (slotBase offset s.stride destSlot)) := by
  have start : payloadStart s = 2 := by simp [payloadStart, Shape.stride,var,DeclaredBanks.codec_eq, DeclaredBanks.format]
  have width := start_width s
  intro j hj
  right
  simp only [Pointer.add]
  rcases Nat.lt_trichotomy fromSlot destSlot with smaller | same | greater
  · left; have := slots_disjoint (offset := offset) (stride := s.stride) smaller; omega
  · subst fromSlot; right; omega
  · right; have := slots_disjoint (offset := offset) (stride := s.stride) greater; omega

theorem different_bank_safe (origin : Pointer) (src dst : Descriptor) (fromSlot destSlot n : Nat)
    (disjoint : Separate src dst) (source : fromSlot < src.shape.capacity)
    (dest : destSlot < dst.shape.capacity) (var : dst.shape.isVariable = true)
    (fits : n ≤ src.shape.width) :
    Safe ((origin.add (slotBase src.offset src.shape.stride fromSlot)).add (payloadStart src.shape)) n
      (origin.add (slotBase dst.offset dst.shape.stride destSlot)) := by
  have sEnd : slotBase src.offset src.shape.stride fromSlot + src.shape.stride ≤ src.endPos :=
    slots_disjoint source
  have dEnd : slotBase dst.offset dst.shape.stride destSlot + dst.shape.stride ≤ dst.endPos :=
    slots_disjoint dest
  have lo (d : Descriptor) (k : Nat) : d.offset ≤ slotBase d.offset d.shape.stride k := by simp [slotBase]
  have sLo := lo src fromSlot
  have dLo := lo dst destSlot
  have width := start_width src.shape
  have headerRoom : 2 ≤ dst.shape.stride := by simp [Shape.stride,var]
  intro j hj
  right
  simp only [Pointer.add]
  rcases disjoint with left | right <;> omega

end RegScript.CSource.BankMemmove
