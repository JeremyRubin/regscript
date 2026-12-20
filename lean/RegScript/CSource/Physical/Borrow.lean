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

theorem withBanks_view (f : File) (arena : BankStorage.Arena)
    (placed : DequeControl.Placed payload bytes b bankBytes) :
    (f.withBanks b bankBytes arena placed).view = f.view := by
  funext r
  have size := f.sizes r
  have reg := r.isLt
  simp only [File.view,MemoryServices.registers,slotValue,File.withBanks,
    (show layout.width = 520 from rfl),size,if_true,address,readBytes]
  apply List.map_congr_left
  intro i mem
  have lt := List.mem_range.mp mem
  rcases placed with ⟨_,⟨origin,_⟩ | ⟨origin,_⟩⟩ <;>
    simp only [Pointer.add,origin] <;> rw [if_neg (by omega)]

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

/-- An inline write to any named register preserves the bytes of a
borrowed bank span, even for resident banks in the same block. -/
theorem put_preserves_span (f : File) (placed : DequeControl.Placed payload bytes b bankBytes)
    (r : Register) (v : CellWrite.Span) (short : v.len ≤ 520) (p : DeclaredBanks.Borrow)
    (inside : p.address + p.len ≤ bankBytes) :
    (bankSpan b p).bytes (f.put r v short).memory = (bankSpan b p).bytes f.memory := by
  have reg := r.isLt
  have away := (DequeControl.arena_bounds placed inside).2
  cases source : v.data with
  | none => simp [bankSpan,CellWrite.Span.bytes,File.put,inlineWrite,source,Memory.setLength]
  | some src =>
    simp only [bankSpan,CellWrite.Span.bytes,File.put,inlineWrite,source,Memory.setLength,address]
    apply memmove_apart
    unfold Apart
    dsimp only at away ⊢
    omega

end RegScript.CSource.ResidentRegisters
