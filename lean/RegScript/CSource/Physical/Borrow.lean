import RegScript.CSource.Physical.Arena

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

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
