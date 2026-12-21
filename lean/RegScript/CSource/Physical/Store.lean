import RegScript.CSource.Physical.Slot

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks BankStorage

/-- A materialized operand occupies a separate block. The destination
is relative to the bank suffix, after the entire cursor prefix.
Only the reserved bytes of the new arena can be published. -/
def File.store (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (a : Arena)
    (d : Descriptor) (forward : Nat) (v : Bytes) : Arena :=
  let src : Pointer := ⟨b.origin.block + 1,0⟩
  let origin := b.origin.add (4*b.slots)
  let m := argumentMemory (f.shared b bankBytes a) src.block v
  let next := BankMemmove.copy m.byte (origin.add (slotStart d forward)) d.shape src v.length
  fun k => if k < bankBytes then BankMemmove.arena next origin k else a k

theorem File.store_eq (f : File) (b : BatchCursor.Storage) {bankBytes : Nat} {t : Table}
    (valid : t.valid) (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000)
    {d : Descriptor} (member : d ∈ t.banks) {forward : Nat} (live : forward ≤ d.shape.capacity)
    {v : Bytes} (size : v.length ≤ d.shape.width) :
    let i := Deque.index d.first forward d.shape.capacity
    let old := project t.arena d.offset d.shape.stride i
    f.store b bankBytes t.arena d forward v =
      replaceSlot t.arena d.offset d.shape.stride i (DeclaredBanks.put d.shape old v) := by
  let origin := b.origin.add (4*b.slots)
  let src : Pointer := ⟨b.origin.block + 1,0⟩
  let m := argumentMemory (f.shared b bankBytes t.arena) src.block v
  let i := Deque.index d.first forward d.shape.capacity
  let start := slotBase d.offset d.shape.stride i
  obtain ⟨_,eq,_,hi⟩ := slot_backed valid fits bound member live
  change slotStart d forward = start at eq
  change slotStart d forward + d.shape.stride ≤ bankBytes at hi
  rw [eq] at hi
  have before (k : Nat) (inside : k < bankBytes) : BankMemmove.arena m.byte origin k = t.arena k := by
    simp only [BankMemmove.arena,m,src,argumentMemory,origin,Pointer.add,Nat.left_eq_add,Nat.one_ne_zero,↓reduceIte]
    simpa [Pointer.add] using slot_byte (b := b) (start := k) (i := 0) f t.arena (by omega : k + 0 < bankBytes)
  have old : project (BankMemmove.arena m.byte origin) d.offset d.shape.stride i =
      project t.arena d.offset d.shape.stride i := by
    funext k
    unfold project
    split
    · exact before _ (by omega)
    · rfl
  have written := BankMemmove.copy_eq m.byte origin src d.offset i d.shape v.length size
    (fun _ => BankMemmove.separate_allocation _ _ _ (by simp [src,origin,Pointer.add]))
  dsimp only at written ⊢
  have input : readBytes m.byte src v.length = v := argument_bytes _ _ _
  rw [old,input] at written
  funext k
  unfold File.store
  dsimp only
  rw [eq]
  by_cases inside : k < bankBytes
  · rw [if_pos inside,written]
    simp only [replaceSlot,before k inside]
    rfl
  · rw [if_neg inside,replace_outside _ _ _ _ _ _ (Or.inr (Nat.le_trans hi (Nat.le_of_not_gt inside)))]

end RegScript.CSource.ResidentRegisters
