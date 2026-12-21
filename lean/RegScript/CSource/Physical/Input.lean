import RegScript.CSource.Physical.DigestCopy
import RegScript.CSource.Bank.Slots

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks BankStorage

/-- Only computed values use a temporary. Registers and bank slots
borrow workspace pointers. SIGHASH borrows a row of the machine. -/
inductive ValueInput where
  | buffer (v : Bytes)
  | pointer (src : Pointer) (len : Nat)
  | digest (cache : Sighash.Cache) (row : Fin 7)

def ValueInput.length : ValueInput → Nat
  | .buffer v => v.length
  | .pointer _ n => n
  | .digest _ _ => Sighash.program.width

def File.input (f : File) (r : Register) : Option ValueInput := do
  let .cell ⟨some p,n⟩ ← Operand.readCell (fun _ _ _ => none) layout f.memory r.val | none
  return .pointer p n

theorem File.input_eq (f : File) (r : Register) :
    f.input r = some (.pointer (layout.ptr r.val) (f.memory.length r.val).toNat) := by
  simp only [File.input,Operand.readCell,cell_code,RestrictedC.externalCell,RestrictedC.CellLimit.eval,
    show layout.width = 520 from rfl,Nat.not_lt_of_ge (f.sizes r),↓reduceIte]
  rfl

/-- A bank pointer must have named a live slot at the time of the
read. A later plural selector can lower the count before the copy.
The addressing and all bytes must still agree with the read. -/
def ValueInput.names (f : File) (b : BatchCursor.Storage) (t : Table) (v : Bytes) : ValueInput → Prop
  | .buffer w => w = v
  | .digest c i => (c.slots i).val = v
  | .pointer src n =>
    (∃ r : Register, src = layout.ptr r.val ∧ n = (f.memory.length r.val).toNat ∧ f.view r = v) ∨
    ∃ old : Table, old.valid ∧ t.slots = old.slots ∧
      ∃ (id : Nat) (d : Descriptor) (i : Nat), old.banks[id]? = some d ∧ i < d.count ∧
        let p := borrowAt old.arena d i
        src = (b.origin.add (4*b.slots)).add p.address ∧ n = p.len ∧ p.bytes old.arena = v

theorem ValueInput.names.retain {f : File} {b : BatchCursor.Storage} {t u : Table} {v : Bytes}
    {x : ValueInput} (h : x.names f b t v) (same : u.slots = t.slots) : x.names f b u v := by
  cases x with
  | buffer _ | digest _ _ => exact h
  | pointer _ _ =>
    rcases h with reg | ⟨old,valid,layout,slot⟩
    · exact Or.inl reg
    · exact Or.inr ⟨old,valid,same.trans layout,slot⟩

theorem ValueInput.names_length {f : File} {b : BatchCursor.Storage} {t : Table} {v : Bytes}
    {x : ValueInput} (h : x.names f b t v) : x.length = v.length := by
  cases x with
  | buffer w => exact congrArg List.length h
  | digest c i =>
    exact Sighash.digest_width.trans ((c.slots i).property.symm.trans (congrArg List.length h))
  | pointer p n =>
    rcases h with ⟨r,rfl,rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl⟩
    · simp [ValueInput.length,File.view,MemoryServices.registers,slotValue,readBytes,
        show layout.width = 520 from rfl,f.sizes r]
    · simp [ValueInput.length,DeclaredBanks.Borrow.bytes]

def File.storeInput (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (a : Arena)
    (d : Descriptor) (forward : Nat) : ValueInput → Arena
  | .buffer v => f.store b bankBytes a d forward v
  | .digest c i => f.storeDigest b bankBytes a d forward c i
  | .pointer src n =>
    let origin := b.origin.add (4*b.slots)
    let m := f.shared b bankBytes a
    let next := BankMemmove.copy m.byte (origin.add (slotStart d forward)) d.shape src n
    fun k => if k < bankBytes then BankMemmove.arena next origin k else a k

theorem File.storeInput_eq (f : File) (b : BatchCursor.Storage) {bankBytes : Nat} {t : Table}
    (valid : t.valid) (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000)
    {d : Descriptor} (member : d ∈ t.banks) {forward : Nat} (live : forward ≤ d.shape.capacity)
    {x : ValueInput} {v : Bytes} (names : x.names f b t v) (size : v.length ≤ d.shape.width) :
    f.storeInput b bankBytes t.arena d forward x = f.store b bankBytes t.arena d forward v := by
  cases x with
  | buffer w => exact congrArg (f.store b bankBytes t.arena d forward) names
  | digest c i =>
    change (c.slots i).val = v at names
    subst v
    exact f.store_digest b valid fits bound member live c i size
  | pointer p n =>
    have length := ValueInput.names_length names
    have small : n ≤ d.shape.width := Nat.le_trans (Nat.le_of_eq length) size
    let origin := b.origin.add (4*b.slots)
    have copy : BankMemmove.copy (f.shared b bankBytes t.arena).byte (origin.add (slotStart d forward))
        d.shape p n = (f.shared b bankBytes (f.store b bankBytes t.arena d forward v)).byte := by
      rcases names with ⟨r,rfl,rfl,rfl⟩ |
          ⟨old,good,same,srcId,src,pos,fromBank,within,rfl,rfl,rfl⟩
      · exact (f.store_register b bound valid fits member live r small).2
      · obtain ⟨_,prev⟩ := slots_member same member
        obtain ⟨dstId,toBank⟩ := List.mem_iff_getElem?.mp prev
        have room := slots_fits same fits
        have moved := (f.store_bank b good room bound fromBank toBank within live small).2
        rw [slot_eq f good room bound (List.mem_of_getElem? fromBank) within] at moved
        rw [show t.arena = old.arena from congrArg Prod.fst same,borrowAt_bytes]
        exact moved
    funext k
    rw [File.storeInput]
    dsimp only
    rw [copy]
    split
    · rename_i inside
      simpa [BankMemmove.arena,Pointer.add] using
        slot_byte (b := b) (start := k) (i := 0) f
          (f.store b bankBytes t.arena d forward v) (by omega : k+0 < bankBytes)
    · rename_i outside
      simp only [File.store,if_neg outside]

end RegScript.CSource.ResidentRegisters
