import RegScript.CSource.Physical.Borrow

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

variable {payload bytes bankBytes : Nat} {b : BatchCursor.Storage}

/-- A successful peek supplies the concrete address of the selected
live value, including its displacement past a possible length field. -/
theorem peek_span (f : File) (placed : DequeControl.Placed payload bytes b bankBytes)
    {t : Table} {d : Descriptor} {id age : Nat} {v : Bytes}
    (valid : t.valid) (fits : t.fits bankBytes) (selected : t.banks[id]? = some d)
    (hit : t.peek id age = some v) :
    let p := borrowAt t.arena d (d.count - 1 - age)
    let m := (f.withBanks b bankBytes t.arena placed).memory
    age < d.count ∧ p.len ≤ 520 ∧ (bankSpan b p).valid m ∧ (bankSpan b p).bytes m = v := by
  simp only [Table.peek,selected,bind,Option.bind_some,DeclaredBanks.peek] at hit
  split at hit
  · rename_i live
    change age < d.count at live
    have forward : d.count - 1 - age < d.count := by omega
    have mem := List.mem_iff_getElem?.mpr ⟨id,selected⟩
    have bound : bankBytes ≤ 520000 := by have := placed.1; omega
    obtain ⟨_,_,width,slot,hi⟩ := borrow_backed valid fits bound mem forward
    obtain ⟨ok,read⟩ := bank_span f placed t.arena (Nat.le_trans slot hi)
    refine ⟨live,Nat.le_trans width (valid.1 d mem).1.2.2,ok,?_⟩
    rw [read,borrowAt_bytes]
    simpa only [ring_eq,RestrictedC.ringProgram,RestrictedC.RingPosition.eval,Descriptor.resident]
      using Option.some.inj hit
  · contradiction

/-- Feeding the bank pointer straight to write_cell has the same
register result as materializing the value in a temporary block. -/
theorem peek_write (f : File) (placed : DequeControl.Placed payload bytes b bankBytes)
    (providers : Providers Unit) (r : Register) {t : Table} {d : Descriptor}
    {id age : Nat} {v : Bytes} (valid : t.valid) (fits : t.fits bankBytes)
    (selected : t.banks[id]? = some d) (hit : t.peek id age = some v) :
    let span := bankSpan b (borrowAt t.arena d (d.count - 1 - age))
    let file := f.withBanks b bankBytes t.arena placed
    ∃ (short : span.len ≤ 520) (size : v.length ≤ 520),
      call providers layout file.memory r.val span = some (true,(file.put r span short).memory) ∧
      (file.put r span short).view = (f.write r v size).view := by
  let span := bankSpan b (borrowAt t.arena d (d.count - 1 - age))
  let file := f.withBanks b bankBytes t.arena placed
  obtain ⟨_,short,ok,read⟩ := peek_span f placed valid fits selected hit
  have size : v.length ≤ 520 := by
    rw [← read]
    simpa [bankSpan,CellWrite.Span.bytes,readBytes] using short
  refine ⟨short,size,?_⟩
  let state : ReleaseMachine.State := {registers := f.view}
  have same : state.registers = file.view := (withBanks_view f t.arena placed).symm
  have direct := file.put_source providers r span ok short state same
  refine ⟨direct.1,?_⟩
  have answer := direct.2
  change span.bytes file.memory = v at read
  rw [MemoryServices.write_eq,read] at answer
  have eq := Option.some.inj (answer.symm.trans (f.write_eq r v size state rfl))
  exact congrArg (fun p => p.2.registers) eq

end RegScript.CSource.ResidentRegisters
