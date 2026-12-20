import RegScript.CSource.Bank.Backing
import RegScript.CSource.Directory.Bounds
import RegScript.CSource.Physical.Registers

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

/-- Recombine the live register cells with the cursor and bank views.
Only the reserved part of the selected block supplies bank memory. -/
def File.withBanks (f : File) (b : BatchCursor.Storage) (bankBytes : Nat)
    (arena : BankStorage.Arena) {payload bytes : Nat}
    (placed : DequeControl.Placed payload bytes b bankBytes) : File where
  memory := { f.memory with
    capacity := fun i => if i = b.origin.block then b.origin.offset + 4*b.slots + bankBytes
      else f.memory.capacity i
    byte := fun q => if q.block = b.origin.block ∧ b.origin.offset ≤ q.offset ∧
        q.offset < b.origin.offset + 4*b.slots + bankBytes
      then (b.withBank arena).mem q else f.memory.byte q }
  backed := by
    rcases placed with ⟨_,⟨origin,_⟩ | ⟨origin,_⟩⟩
    · simp [origin]; omega
    · simpa [origin] using f.backed
  sizes := f.sizes

variable {payload bytes bankBytes : Nat} {b : BatchCursor.Storage}

def bankSpan (b : BatchCursor.Storage) (p : DeclaredBanks.Borrow) : CellWrite.Span :=
  ⟨some ((b.origin.add (4*b.slots)).add p.address),p.len⟩

theorem bank_span (f : File) (placed : DequeControl.Placed payload bytes b bankBytes)
    (arena : BankStorage.Arena) {p : DeclaredBanks.Borrow} (range : p.address + p.len ≤ bankBytes) :
    let m := (f.withBanks b bankBytes arena placed).memory
    (bankSpan b p).valid m ∧ (bankSpan b p).bytes m = p.bytes arena := by
  constructor
  · simp [bankSpan,CellWrite.Span.valid,File.withBanks,Pointer.add]
    omega
  · apply List.ext_getElem
    · simp [bankSpan,CellWrite.Span.bytes,readBytes,DeclaredBanks.Borrow.bytes]
    · intro i hi _
      have live : i < p.len := by simpa [bankSpan,CellWrite.Span.bytes,readBytes] using hi
      simp only [bankSpan,CellWrite.Span.bytes,readBytes,List.getElem_map,List.getElem_range,
        DeclaredBanks.Borrow.bytes,List.getElem_ofFn,File.withBanks,Pointer.add,BatchCursor.Storage.withBank,true_and]
      rw [if_pos (by omega),if_pos (by omega)]
      congr 1
      omega

/-- Snapshots of the C pointer and length agree with the physical
interpreter's saved parts, including an empty part at arena end. -/
theorem captured_span (f : File) (placed : DequeControl.Placed payload bytes b bankBytes)
    {t next : Table} {id n : Nat} {parts : List DeclaredBanks.Borrow}
    (valid : t.valid) (fits : t.fits bankBytes) (ok : t.capture id n = some (parts,next))
    {p : DeclaredBanks.Borrow} (member : p ∈ parts) :
    let m := (f.withBanks b bankBytes next.arena placed).memory
    (bankSpan b p).valid m ∧ (bankSpan b p).bytes m = p.bytes t.arena := by
  have bound : bankBytes ≤ 520000 := by have := placed.1; omega
  have range := capture_backed valid fits bound ok p member
  rw [capture_arena ok]
  exact bank_span f placed t.arena range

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

end RegScript.CSource.ResidentRegisters
