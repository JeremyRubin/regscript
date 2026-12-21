import RegScript.CSource.Bank.Backing
import RegScript.CSource.Batch.Memory
import RegScript.CSource.Physical.Registers

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

/-- Recombine the live register cells with the cursor and bank views.
Only the reserved part of the selected block supplies bank memory. -/
def File.shared (f : File) (b : BatchCursor.Storage) (bankBytes : Nat)
    (arena : BankStorage.Arena) : Memory Unit :=
  { f.memory with
    capacity := fun i => if i = b.origin.block then b.origin.offset + 4*b.slots + bankBytes
      else f.memory.capacity i
    byte := fun q => if q.block = b.origin.block ∧ b.origin.offset ≤ q.offset ∧
        q.offset < b.origin.offset + 4*b.slots + bankBytes
      then (b.withBank arena).mem q else f.memory.byte q }

variable {bankBytes : Nat} {b : BatchCursor.Storage}

def bankSpan (b : BatchCursor.Storage) (p : DeclaredBanks.Borrow) : CellWrite.Span :=
  ⟨some ((b.origin.add (4*b.slots)).add p.address),p.len⟩

theorem bank_span (f : File)
    (arena : BankStorage.Arena) {p : DeclaredBanks.Borrow} (range : p.address + p.len ≤ bankBytes) :
    let m := f.shared b bankBytes arena
    (bankSpan b p).valid m ∧ (bankSpan b p).bytes m = p.bytes arena := by
  constructor
  · simp [bankSpan,CellWrite.Span.valid,File.shared,Pointer.add]
    omega
  · apply List.ext_getElem
    · simp [bankSpan,CellWrite.Span.bytes,readBytes,DeclaredBanks.Borrow.bytes]
    · intro i hi _
      have live : i < p.len := by simpa [bankSpan,CellWrite.Span.bytes,readBytes] using hi
      simp only [bankSpan,CellWrite.Span.bytes,readBytes,List.getElem_map,List.getElem_range,
        DeclaredBanks.Borrow.bytes,List.getElem_ofFn,File.shared,Pointer.add,BatchCursor.Storage.withBank,true_and]
      rw [if_pos (by omega),if_pos (by omega)]
      congr 1
      omega

/-- Snapshots of the C pointer and length agree with the physical
interpreter's saved parts, including an empty part at arena end. -/
theorem captured_span (f : File) (bound : bankBytes ≤ 520000)
    {t next : Table} {id n : Nat} {parts : List DeclaredBanks.Borrow}
    (valid : t.valid) (fits : t.fits bankBytes) (ok : t.capture id n = some (parts,next))
    {p : DeclaredBanks.Borrow} (member : p ∈ parts) :
    let m := f.shared b bankBytes next.arena
    (bankSpan b p).valid m ∧ (bankSpan b p).bytes m = p.bytes t.arena := by
  have range := capture_backed valid fits bound ok p member
  rw [capture_arena ok]
  exact bank_span (b := b) f t.arena range

end RegScript.CSource.ResidentRegisters
