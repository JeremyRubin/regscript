import RegScript.CSource.Physical.Arena

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks BankStorage

def slotStart (d : Descriptor) (forward : Nat) : Nat :=
  let i := Deque.indexCode.eval d.first.toUInt32 forward.toUInt32 d.shape.capacity.toUInt32
  slotCode.eval d.offset.toUInt32.toNat d.shape.stride.toUInt32.toNat i.toNat

/-- Read the two unsigned bytes using the shifts and offsets from
deque_value. The saved address is relative to the bank arena. -/
def slot (m : Memory Unit) (b : BatchCursor.Storage) (d : Descriptor) (forward : Nat) :
    DeclaredBanks.Borrow :=
  let start := slotStart d forward
  if d.shape.stride = d.shape.width then ⟨start,d.shape.width⟩
  else
    let p := (b.origin.add (4*b.slots)).add start
    let lo := (m.byte (p.add codec.lo)).toUInt32
    let hi := (m.byte (p.add codec.hi)).toUInt32
    ⟨start + codec.header,(lo ||| (hi <<< codec.bits.toUInt32)).toNat⟩

private theorem length_eq (lo hi : UInt8) :
    (lo.toUInt32 ||| (hi.toUInt32 <<< (8 : UInt32))).toNat = lo.toNat ||| (hi.toNat <<< 8) := by
  rw [UInt32.toNat_or,UInt8.toNat_toUInt32]
  congr 1
  simp only [UInt32.toNat_shiftLeft,UInt8.toNat_toUInt32,UInt32.reduceToNat]
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  change hi.toNat * 256 < 2^32
  have := hi.toNat_lt
  omega

variable {b : BatchCursor.Storage} {bankBytes : Nat} {t : Table} {d : Descriptor}

theorem slot_byte (f : File) (a : Arena) {start i : Nat} (inside : start + i < bankBytes) :
    (f.shared b bankBytes a).byte (((b.origin.add (4*b.slots)).add start).add i) = a (start+i) := by
  simp only [File.shared,Pointer.add,BatchCursor.Storage.withBank,true_and]
  rw [if_pos (by omega),if_pos (by omega)]
  congr 1
  omega

theorem slot_eq (f : File) (valid : t.valid) (fits : t.fits bankBytes)
    (bound : bankBytes ≤ 520000) (member : d ∈ t.banks) {forward : Nat} (live : forward < d.count) :
    slot (f.shared b bankBytes t.arena) b d forward = borrowAt t.arena d forward := by
  have used : d.count ≤ d.shape.capacity := (valid.1 d member).1.2.1
  obtain ⟨_,eq,_,hi⟩ := slot_backed valid fits bound member (Nat.le_trans (Nat.le_of_lt live) used)
  rw [eq] at hi
  unfold slot slotStart borrowAt
  dsimp only
  rw [eq]
  split
  · rfl
  · rename_i variableWidth
    have stride : d.shape.stride = d.shape.width + 2 := by
      cases v : d.shape.isVariable <;> simp [Shape.stride,v] at variableWidth ⊢
    rw [codec_eq]
    simp only [format,Nat.toUInt32,UInt32.reduceOfNat]
    rw [length_eq,slot_byte f t.arena (by omega),slot_byte f t.arena (by omega)]
    rfl

/-- The payload of a live slot fits in the reserved memory. An
empty span needs no payload access. -/
theorem slot_span (f : File) (valid : t.valid) (fits : t.fits bankBytes)
    (bound : bankBytes ≤ 520000) (member : d ∈ t.banks) {forward : Nat} (live : forward < d.count) :
    let m := f.shared b bankBytes t.arena
    let v := bankSpan b (slot m b d forward)
    v.len ≤ 520 ∧ v.valid m ∧ v.bytes m = (d.resident t.arena).at d.offset d.shape forward := by
  dsimp only
  rw [slot_eq f valid fits bound member live]
  obtain ⟨_,_,width,slot,hi⟩ := borrow_backed valid fits bound member live
  obtain ⟨ok,read⟩ := bank_span (b := b) f t.arena (Nat.le_trans slot hi)
  exact ⟨Nat.le_trans width (valid.1 d member).1.2.2,ok,read.trans (borrowAt_bytes ..)⟩

end RegScript.CSource.ResidentRegisters
