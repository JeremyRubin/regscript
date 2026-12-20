import RegScript.CSource.Physical.Store

namespace RegScript.CSource.ResidentRegisters
open CellWrite DeclaredBanks BankStorage

/-- Apply the copy theorem from the beginning of the block so it
also sees any prefix occupied by named registers and cursors. -/
private theorem outside_slot (m : BankMemmove.Memory) (dst src p : Pointer) (s : Shape) (n : Nat)
    (separate : src.block ≠ dst.block) (size : n ≤ s.width)
    (away : p.block = dst.block → p.offset < dst.offset ∨ dst.offset + s.stride ≤ p.offset) :
    BankMemmove.copy m dst s src n p = m p := by
  by_cases same : p.block = dst.block
  · let base : Pointer := ⟨dst.block,0⟩
    have start : base.add (slotBase dst.offset s.stride 0) = dst := by
      simp [base,Pointer.add,slotBase]
    have atP : base.add p.offset = p := by simp [base,Pointer.add,← same]
    have change := BankMemmove.copy_eq m base src dst.offset 0 s n size
      (fun _ => BankMemmove.separate_allocation _ _ _ separate)
    dsimp only at change
    rw [start] at change
    have eq := congrFun change p.offset
    rw [replace_outside _ _ _ _ _ p.offset (by simpa [slotBase] using away same)] at eq
    simpa only [BankMemmove.arena,atP] using eq
  · exact BankMemmove.other_block_unchanged _ _ _ _ _ _ same

/-- Publishing the bounded arena and rebuilding shared memory
reproduces the entire header and payload copy. In particular no
change to a cursor or register can be hidden by taking the suffix. -/
theorem File.store_shared (f : File) (b : BatchCursor.Storage) {bankBytes : Nat} {t : Table}
    (valid : t.valid) (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000)
    {d : Descriptor} (member : d ∈ t.banks) {forward : Nat} (live : forward ≤ d.shape.capacity)
    {v : Bytes} (size : v.length ≤ d.shape.width) :
    let src : Pointer := ⟨b.origin.block + 1,0⟩
    let origin := b.origin.add (4*b.slots)
    let m := argumentMemory (f.shared b bankBytes t.arena) src.block v
    let a := f.store b bankBytes t.arena d forward v
    BankMemmove.copy m.byte (origin.add (slotStart d forward)) d.shape src v.length =
      (argumentMemory (f.shared b bankBytes a) src.block v).byte := by
  intro src origin m a
  have hi : slotStart d forward + d.shape.stride ≤ bankBytes :=
    (slot_backed valid fits bound member live).2.2.2
  funext p
  by_cases inside : p.block = origin.block ∧ origin.offset ≤ p.offset ∧
      p.offset < origin.offset + bankBytes
  · let k := p.offset - origin.offset
    have liveK : k < bankBytes := by unfold k; omega
    have atP : origin.add k = p := by
      simp [Pointer.add,← inside.1,k,Nat.add_sub_of_le inside.2.1]
    have read : (f.shared b bankBytes a).byte (origin.add k) = a k := by
      simpa [origin,Pointer.add] using
        slot_byte (b := b) (start := k) (i := 0) f a (by omega : k + 0 < bankBytes)
    rw [← atP]
    have other : (origin.add k).block ≠ src.block := by simp [src,origin,Pointer.add]
    simp only [argumentMemory,other,↓reduceIte,read]
    unfold a File.store
    dsimp only
    rw [if_pos liveK]
    rfl
  · rw [outside_slot m.byte (origin.add (slotStart d forward)) src p d.shape v.length (by simp [src,origin,Pointer.add]) size (by
        simp only [Pointer.add]; intro; omega)]
    simp only [m,argumentMemory,File.shared,BatchCursor.Storage.withBank,origin,Pointer.add] at inside ⊢
    repeat' first | rfl | split | omega

end RegScript.CSource.ResidentRegisters
