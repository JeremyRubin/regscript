import RegScript.CSource.Physical.Direct
import RegScript.CSource.Directory.Bounds

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

def File.withBanks (f : File) (b : BatchCursor.Storage) (bankBytes : Nat)
    (arena : BankStorage.Arena) {payload bytes : Nat}
    (placed : DequeControl.Placed payload bytes b bankBytes) : File where
  memory := f.shared b bankBytes arena
  backed := by
    rcases placed with ⟨_,⟨origin,_⟩ | ⟨origin,_⟩⟩
    · simp [File.shared,origin]; omega
    · simpa [File.shared,origin] using f.backed
  sizes := f.sizes

variable {payload bytes bankBytes : Nat} {b : BatchCursor.Storage}

theorem withBanks_view (f : File) (arena : BankStorage.Arena)
    (placed : DequeControl.Placed payload bytes b bankBytes) :
    (f.withBanks b bankBytes arena placed).view = f.view := by
  funext r
  have size := f.sizes r
  have reg := r.isLt
  simp only [File.view,MemoryServices.registers,slotValue,File.withBanks,File.shared,
    (show layout.width = 520 from rfl),size,if_true,address,readBytes]
  apply List.map_congr_left
  intro i mem
  have lt := List.mem_range.mp mem
  rcases placed with ⟨_,⟨origin,_⟩ | ⟨origin,_⟩⟩ <;>
    simp only [Pointer.add,origin] <;> rw [if_neg (by omega)]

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

/-- A register assignment can run before or after reassembling the
reserved block. This compares every byte, capacity and length word. -/
theorem write_shared (f : File) (placed : DequeControl.Placed payload bytes b bankBytes)
    (a : BankStorage.Arena) (r : Register) (v : Bytes) (short : v.length ≤ 520) :
    (f.write r v short).shared b bankBytes a =
      ((f.withBanks b bankBytes a placed).write r v short).memory := by
  have reg := r.isLt
  simp only [File.write,File.withBanks,File.put,File.argument,argumentMemory,
    temporary,inlineWrite,Memory.setLength,File.shared,address,Memory.mk.injEq]
  refine ⟨?_,?_,by trivial,by trivial⟩
  · funext i
    rcases placed with ⟨_,⟨origin,_⟩ | ⟨origin,_⟩⟩ <;>
      simp only [origin] <;> (repeat' first | rfl | split | omega)
  · funext p
    rcases placed with ⟨_,⟨origin,_⟩ | ⟨origin,_⟩⟩ <;>
      simp only [origin,memmove,Pointer.add] <;> (repeat' first | rfl | split | omega)

/-- WRITE, PUSH and BWRITE may read the named register in place.
The entire register precedes a resident arena or belongs to a
different allocation, including when the input length is zero. -/
theorem File.store_register (f : File) (placed : DequeControl.Placed payload bytes b bankBytes)
    {t : Table} (valid : t.valid) (fits : t.fits bankBytes)
    {d : Descriptor} (member : d ∈ t.banks) {forward : Nat} (live : forward ≤ d.shape.capacity)
    (r : Register) (size : (f.memory.length r.val).toNat ≤ d.shape.width) :
    let m := f.shared b bankBytes t.arena
    let n := (m.length r.val).toNat
    let dst := (b.origin.add (4*b.slots)).add (slotStart d forward)
    (CellWrite.Span.mk (some (layout.ptr r.val)) n).valid m ∧
      BankMemmove.copy m.byte dst d.shape (layout.ptr r.val) n =
        (f.shared b bankBytes (f.store b bankBytes t.arena d forward (f.view r))).byte := by
  intro m n dst
  have bound : bankBytes ≤ 520000 := by have := placed.1; omega
  have short : n ≤ 520 := f.sizes r
  have reg := r.isLt
  let file := f.withBanks b bankBytes t.arena placed
  have read : f.view r = readBytes m.byte (layout.ptr r.val) n := by
    rw [← withBanks_view f t.arena placed]
    change file.view r = _
    simp only [File.view,MemoryServices.registers,slotValue,(show layout.width = 520 from rfl),
      file.sizes r,if_true]
    rfl
  constructor
  · have room : 7800 ≤ m.capacity 0 := file.backed
    rw [address]
    simp only [CellWrite.Span.valid]
    omega
  · rw [read]
    apply f.store_pointer b valid fits bound member live _ n size
    intro _
    rw [address]
    rcases placed with ⟨_,⟨origin,_⟩ | ⟨origin,_⟩⟩
    · apply BankMemmove.before
      simp only [origin,Pointer.add]
      omega
    · apply BankMemmove.separate_allocation
      simp [origin,Pointer.add]

end RegScript.CSource.ResidentRegisters
