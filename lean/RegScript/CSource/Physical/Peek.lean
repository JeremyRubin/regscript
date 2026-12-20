import RegScript.CSource.Physical.Borrow
import RegScript.CSource.Physical.Read

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

variable {bankBytes : Nat}

/-- Feeding the bank pointer straight to write_cell has the same
register result as materializing the value in a temporary block. -/
theorem peek_write (f : File) (b : BatchCursor.Storage) (bound : bankBytes ≤ 520000)
    (providers : Providers Unit) (r : Register) {t : Table} {d : Descriptor}
    {id age : Nat} {v : Bytes} (valid : t.valid) (fits : t.fits bankBytes)
    (selected : t.banks[id]? = some d) (hit : t.peek id age = some v) :
    let span := bankSpan b (slot (f.shared b bankBytes t.arena) b d (ring.peek.eval d.count age))
    let file := f.withBanks b bankBytes t.arena
    ∃ (short : span.len ≤ 520) (size : v.length ≤ 520),
      call providers layout file.memory r.val span = some (true,(file.put r span short).memory) ∧
      (file.put r span short).view = (f.write r v size).view := by
  let span := bankSpan b (slot (f.shared b bankBytes t.arena) b d (ring.peek.eval d.count age))
  let file := f.withBanks b bankBytes t.arena
  obtain ⟨_,short,ok,read⟩ := peek_span f b bound valid fits selected hit
  have size : v.length ≤ 520 := by
    rw [← read]
    simpa [bankSpan,CellWrite.Span.bytes,readBytes] using short
  refine ⟨short,size,?_⟩
  let state : ReleaseMachine.State := {registers := f.view}
  have same : state.registers = file.view := (withBanks_view f b bankBytes t.arena).symm
  have direct := file.put_source providers r span ok short state same
  refine ⟨direct.1,?_⟩
  have answer := direct.2
  change span.bytes file.memory = v at read
  rw [MemoryServices.write_eq,read] at answer
  have eq := Option.some.inj (answer.symm.trans (f.write_eq r v size state rfl))
  exact congrArg (fun p => p.2.registers) eq

end RegScript.CSource.ResidentRegisters
