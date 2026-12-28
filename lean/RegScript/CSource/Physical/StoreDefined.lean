import RegScript.CSource.Physical.Publish

namespace RegScript.CSource.ResidentRegisters
open CellWrite DeclaredBanks BankStorage

/-- Check the length stores and both ranges of the memmove against their
actual allocations. Payload overlap is legal, including a self-copy. -/
private def checkedCopy (m : Memory Unit) (dst : Pointer) (s : Shape)
    (src : Pointer) (n : Nat) : Option BankMemmove.Memory := do
  guard (s.stride = s.width ∨
    (dst.add codec.lo).offset < m.capacity dst.block ∧
    (dst.add codec.hi).offset < m.capacity dst.block)
  guard (src.offset + n ≤ m.capacity src.block)
  guard ((dst.add (BankMemmove.payloadStart s)).offset + n ≤ m.capacity dst.block)
  return BankMemmove.copy m.byte dst s src n

private theorem copy_defined {m : Memory Unit} {dst src : Pointer} {s : Shape} {n : Nat}
    (read : src.offset + n ≤ m.capacity src.block)
    (write : dst.offset + s.stride ≤ m.capacity dst.block) (size : n ≤ s.width) :
    checkedCopy m dst s src n = some (BankMemmove.copy m.byte dst s src n) := by
  have header : s.stride = s.width ∨
      (dst.add codec.lo).offset < m.capacity dst.block ∧
      (dst.add codec.hi).offset < m.capacity dst.block := by
    cases var : s.isVariable <;>
      simp [Shape.stride,var,Pointer.add,codec_eq,format] at write ⊢ <;> omega
  have payload : (dst.add (BankMemmove.payloadStart s)).offset + n ≤ m.capacity dst.block := by
    cases var : s.isVariable <;>
      simp [BankMemmove.payloadStart,Shape.stride,var,Pointer.add,codec_eq,format] at write ⊢ <;> omega
  simp [checkedCopy,guard,header,read,payload]

def File.checkedStoreInput (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (a : Arena)
    (d : Descriptor) (forward : Nat) (x : ValueInput) : Option Arena := do
  let dst := b.origin.add (slotStart d forward)
  let m := f.shared b bankBytes a
  let next ← match x with
    | .buffer v =>
      let src : Pointer := ⟨b.origin.block + 1,0⟩
      checkedCopy (argumentMemory m src.block v) dst d.shape src v.length
    | .digest c i =>
      checkedCopy ((f.argument c.image).shared b bankBytes a) dst d.shape
        (digestPtr i) Sighash.program.width
    | .pointer src n => checkedCopy m dst d.shape src n
  return fun k => if k < bankBytes then BankMemmove.arena next b.origin k else a k

variable {bankBytes : Nat} {t : Table}

/-- Even a previously captured bank operand remains backed after a
plural selector lowers its count. The copy uses the original pointer. -/
theorem File.storeInput_defined (f : File) (b : BatchCursor.Storage)
    (valid : t.valid) (fits : t.fits bankBytes) (bound : bankBytes ≤ 522000)
    {d : Descriptor} (member : d ∈ t.banks) {forward : Nat} (live : forward ≤ d.shape.capacity)
    {x : ValueInput} {v : Bytes} (names : x.names f b t v) (size : v.length ≤ d.shape.width) :
    f.checkedStoreInput b bankBytes t.arena d forward x =
      some (f.storeInput b bankBytes t.arena d forward x) := by
  have slot : slotStart d forward + d.shape.stride ≤ bankBytes :=
    (slot_backed valid fits bound member live).2.2.2
  have len := Nat.le_trans (Nat.le_of_eq (ValueInput.names_length names)) size
  cases x with
  | buffer w =>
    dsimp only [ValueInput.length,File.checkedStoreInput] at len ⊢
    rw [copy_defined (size := len)]
    · rfl
    · simp [argumentMemory]
    · simp [Pointer.add,argumentMemory,File.shared]; omega
  | digest c i =>
    dsimp only [ValueInput.length,File.checkedStoreInput] at len ⊢
    rw [copy_defined (size := len)]
    · rfl
    · exact (f.digest_row b bankBytes t.arena c i).1
    · simp [Pointer.add,File.shared]; omega
  | pointer p n =>
    dsimp only [ValueInput.length,File.checkedStoreInput] at len ⊢
    rw [copy_defined (size := len)]
    · rfl
    · rcases names with ⟨r,rfl,rfl,_⟩ |
        ⟨old,good,same,id,src,i,selected,within,rfl,rfl,_⟩
      · exact (f.store_register b bound valid fits member live r len).1
      · obtain ⟨_,_,_,range,hi⟩ := borrow_backed good (slots_fits same fits) bound
          (List.mem_of_getElem? selected) within
        exact (bank_span (b := b) f t.arena (Nat.le_trans range hi)).1
    · simp [Pointer.add,File.shared]; omega

/-- Only an invalid copy is a fault. Missing banks, incompatible values
and a full bank without overwrite permission are ordinary rejections. -/
def File.checkedPush (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id : Nat) (ow : Bool) (x : ValueInput) : Option (Option (Unit × Table)) := do
  let some d := t.banks[id]? | return none
  if RestrictedC.SlotCodec.reject d.shape.stride d.shape.width x.length ||
      (!ow && d.count == d.shape.capacity) then return none
  let a ← f.checkedStoreInput b bankBytes t.arena d (ring.push.eval d.count 0) x
  let r : Resident := if d.count < d.shape.capacity then ⟨a,d.first,d.count+1⟩
    else ⟨a,ring.advance Deque.index d.first d.shape.capacity,d.count⟩
  return some ((),t.publish id r d)

theorem File.push_defined (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 522000) (id : Nat) (ow : Bool)
    {x : ValueInput} {v : Bytes} (names : x.names f b t v) :
    f.checkedPush b bankBytes t id ow x = some (f.push b bankBytes t id ow x) := by
  unfold File.checkedPush File.push Table.update
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    simp only [bind,Option.bind_some,Descriptor.resident]
    split
    · rename_i bad
      simp [bad,guard,failure]
    · rename_i permitted
      have member := List.mem_of_getElem? selected
      have live : ring.push.eval d.count 0 ≤ d.shape.capacity := by
        rw [ring_eq]
        exact (valid.1 d member).1.2.1
      have size : v.length ≤ d.shape.width := by
        simp [RestrictedC.SlotCodec.reject,ValueInput.names_length names] at permitted
        omega
      rw [f.storeInput_defined b valid fits bound member live names size]
      by_cases room : d.count < d.shape.capacity <;> simp [permitted,room,guard]

def File.checkedReplace (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id age : Nat) (x : ValueInput) : Option (Option (Unit × Table)) := do
  let some d := t.banks[id]? | return none
  if age < d.count ∧ !RestrictedC.SlotCodec.reject d.shape.stride d.shape.width x.length then
    let a ← f.checkedStoreInput b bankBytes t.arena d (ring.peek.eval d.count age) x
    return some ((),t.publish id (d.resident a) d)
  return none

theorem File.replace_defined (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 522000) (id age : Nat)
    {x : ValueInput} {v : Bytes} (names : x.names f b t v) :
    f.checkedReplace b bankBytes t id age x = some (f.replace b bankBytes t id age x) := by
  unfold File.checkedReplace File.replace Table.update
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    simp only [bind,Option.bind_some,Descriptor.resident]
    split
    · rename_i permitted
      have member := List.mem_of_getElem? selected
      have live : ring.peek.eval d.count age ≤ d.shape.capacity := by
        simp only [ring_eq,RestrictedC.ringProgram,RestrictedC.RingPosition.eval]
        exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) (valid.1 d member).1.2.1)
      have size : v.length ≤ d.shape.width := by
        simp [RestrictedC.SlotCodec.reject,ValueInput.names_length names] at permitted
        omega
      rw [f.storeInput_defined b valid fits bound member live names size]
      simp [permitted]
    · rename_i denied
      simp only [denied,↓reduceIte,Option.bind_none,pure]

end RegScript.CSource.ResidentRegisters
