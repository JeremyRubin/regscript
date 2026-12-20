import RegScript.CSource.Physical.Borrow

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks BankStorage

/-- Computed values live in a temporary. A register read instead
hands deque_store its pointer and the length captured at read_cell. -/
inductive BankInput where
  | buffer (v : Bytes)
  | pointer (src : Pointer) (len : Nat)

def BankInput.length : BankInput → Nat
  | .buffer v => v.length
  | .pointer _ n => n

def File.input (f : File) (r : Register) : Option BankInput := do
  let .cell ⟨some p,n⟩ ← Operand.readCell (fun _ _ _ => none) layout f.memory r.val | none
  return .pointer p n

theorem File.input_eq (f : File) (r : Register) :
    f.input r = some (.pointer (layout.ptr r.val) (f.memory.length r.val).toNat) := by
  simp only [File.input,Operand.readCell,cell_code,RestrictedC.externalCell,RestrictedC.CellLimit.eval,
    show layout.width = 520 from rfl,Nat.not_lt_of_ge (f.sizes r),↓reduceIte]
  rfl

/-- Relate an actual operand to the bytes consumed by the specification. -/
def BankInput.names (f : File) (v : Bytes) : BankInput → Prop
  | .buffer w => w = v
  | .pointer src n => ∃ r : Register, src = layout.ptr r.val ∧
      n = (f.memory.length r.val).toNat ∧ f.view r = v

theorem BankInput.names_length {f : File} {v : Bytes} {x : BankInput} (h : x.names f v) :
    x.length = v.length := by
  cases x with
  | buffer w => exact congrArg List.length h
  | pointer p n =>
    obtain ⟨r,rfl,rfl,rfl⟩ := h
    simp [BankInput.length,File.view,MemoryServices.registers,slotValue,readBytes,
      show layout.width = 520 from rfl,f.sizes r]

def File.storeInput (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (a : Arena)
    (d : Descriptor) (forward : Nat) : BankInput → Arena
  | .buffer v => f.store b bankBytes a d forward v
  | .pointer src n =>
    let origin := b.origin.add (4*b.slots)
    let m := f.shared b bankBytes a
    let next := BankMemmove.copy m.byte (origin.add (slotStart d forward)) d.shape src n
    fun k => if k < bankBytes then BankMemmove.arena next origin k else a k

theorem File.storeInput_eq (f : File) (b : BatchCursor.Storage) {bankBytes : Nat} {t : Table}
    (valid : t.valid) (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000)
    {d : Descriptor} (member : d ∈ t.banks) {forward : Nat} (live : forward ≤ d.shape.capacity)
    {x : BankInput} {v : Bytes} (names : x.names f v) (size : v.length ≤ d.shape.width) :
    f.storeInput b bankBytes t.arena d forward x = f.store b bankBytes t.arena d forward v := by
  cases x with
  | buffer w => exact congrArg (f.store b bankBytes t.arena d forward) names
  | pointer p n =>
    have length := BankInput.names_length names
    obtain ⟨r,rfl,rfl,rfl⟩ := names
    have small := Nat.le_trans (Nat.le_of_eq length) size
    have copy := (f.store_register b bound valid fits member live r small).2
    rw [show (f.shared b bankBytes t.arena).length = f.memory.length from rfl] at copy
    funext k
    rw [File.storeInput]
    dsimp only
    rw [copy]
    split
    · rename_i inside
      simpa [BankMemmove.arena,Pointer.add] using
        slot_byte (b := b) (start := k) (i := 0) f
          (f.store b bankBytes t.arena d forward (f.view r)) (by omega : k+0 < bankBytes)
    · rename_i outside
      simp only [File.store,if_neg outside]

end RegScript.CSource.ResidentRegisters
