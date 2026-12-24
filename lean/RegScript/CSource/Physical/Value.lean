import RegScript.CSource.Physical.Input
import RegScript.CSource.Physical.Read

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

variable {f : File} {b : BatchCursor.Storage} {bankBytes : Nat} {t : Table}

def ValueInput.bytes (m : Memory Unit) : ValueInput → Bytes
  | .buffer v => v
  | .digest c i => (c.slots i).val
  | .pointer src n => readBytes m.byte src n

theorem ValueInput.bytes_length (m : Memory Unit) (x : ValueInput) :
    (x.bytes m).length = x.length := by
  cases x with
  | buffer _ => rfl
  | digest c i => exact (c.slots i).property.trans Sighash.digest_width.symm
  | pointer _ _ => simp [ValueInput.bytes,ValueInput.length,readBytes]

/-- A register input comes from read_cell. Its payload is unchanged
when the register and bank views share one allocation. -/
theorem File.input_bytes (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (r : Register) :
    (f.input r).map (ValueInput.bytes (f.shared b bankBytes t.arena)) = some (f.view r) := by
  rw [File.input_eq,← withBanks_view f b bankBytes t.arena]
  let file := f.withBanks b bankBytes t.arena
  change _ = some (file.view r)
  simp only [File.view,MemoryServices.registers,slotValue,(show layout.width = 520 from rfl),
    file.sizes r,if_true]
  rfl

def File.bankInput (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id age : Nat) : Option ValueInput := do
  let ⟨some p,n⟩ ← f.peekSpan b bankBytes t id age | none
  return .pointer p n

/-- Every successful bank lookup yields a pointer, including an
empty slot at the end of the allocation. -/
theorem File.bankInput_bytes (f : File) (b : BatchCursor.Storage)
    (valid : t.valid) (fits : t.fits bankBytes) (bound : bankBytes ≤ 522000) (id age : Nat) :
    (f.bankInput b bankBytes t id age).map (ValueInput.bytes (f.shared b bankBytes t.arena)) =
      t.peek id age := by
  rw [← f.peek_eq b valid fits bound]
  unfold File.bankInput File.peek File.peekSpan
  cases selected : t.banks[id]? with
  | none => rfl
  | some d => by_cases h : age < d.count <;> simp [guard,h,failure,bankSpan,ValueInput.bytes,CellWrite.Span.bytes]

theorem File.bankInput_names (f : File) (b : BatchCursor.Storage)
    (valid : t.valid) (fits : t.fits bankBytes) (bound : bankBytes ≤ 522000)
    {id age : Nat} {x : ValueInput} (hit : f.bankInput b bankBytes t id age = some x) :
    x.names f b t (x.bytes (f.shared b bankBytes t.arena)) := by
  have eq := f.bankInput_bytes b valid fits bound id age
  rw [hit,Option.map_some] at eq
  cases selected : t.banks[id]? with
  | none => simp [File.bankInput,File.peekSpan,selected] at hit
  | some d =>
    obtain ⟨live,_,_,_⟩ := peek_span f b bound valid fits selected eq.symm
    have pos := peek_live live
    have member := List.mem_of_getElem? selected
    have slotEq := slot_eq (b := b) f valid fits bound member pos
    simp only [File.bankInput,File.peekSpan,selected,guard,live,if_true,pure,bind,Option.bind_some,
      slotEq,bankSpan] at hit
    cases hit
    refine Or.inr ⟨t,valid,rfl,id,d,_,selected,pos,rfl,rfl,?_⟩
    rw [borrowAt_bytes]
    have read := (slot_span (b := b) f valid fits bound member pos).2.2
    rw [slotEq] at read
    exact read.symm

theorem File.input_names (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (r : Register) {x : ValueInput} (hit : f.input r = some x) :
    x.names f b t (x.bytes (f.shared b bankBytes t.arena)) := by
  have eq := f.input_bytes b bankBytes t r
  rw [hit,Option.map_some] at eq
  rw [Option.some.inj eq]
  rw [f.input_eq] at hit
  cases hit
  exact Or.inl ⟨r,rfl,rfl,rfl⟩

/-- The named pointer is still readable when a later writer dereferences
it. A successful debit changes neither the allocation nor its length. -/
theorem ValueInput.pointer_valid {src : Pointer} {n : Nat} {v : Bytes}
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 522000)
    (names : (ValueInput.pointer src n).names f b t v) :
    (CellWrite.Span.mk (some src) n).valid (f.shared b bankBytes t.arena) ∧ n ≤ 520 := by
  rcases names with ⟨r,rfl,rfl,_⟩ | ⟨old,valid,same,id,d,i,selected,live,rfl,rfl,_⟩
  · have room : 7800 ≤ (f.shared b bankBytes t.arena).capacity 0 :=
      (f.withBanks b bankBytes t.arena).backed
    have size := f.sizes r
    have reg := r.isLt
    rw [address]
    simp only [CellWrite.Span.valid]
    omega
  · have member := List.mem_of_getElem? selected
    obtain ⟨_,_,width,payload,extent⟩ := borrow_backed valid (slots_fits same fits) bound member live
    exact ⟨(bank_span (b := b) f t.arena (Nat.le_trans payload extent)).1,
      Nat.le_trans width (valid.1 d member).1.2.2⟩

end RegScript.CSource.ResidentRegisters
