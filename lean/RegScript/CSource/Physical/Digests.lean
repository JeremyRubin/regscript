import RegScript.CSource.Physical.Borrow
import RegScript.CSource.Value.Cache

namespace RegScript.CSource

namespace Sighash
open VM

/-- Byte view of Machine.digests, including rows whose flags are clear. -/
def Cache.image (c : Cache) : Bytes :=
  List.ofFn fun k : Fin 224 =>
    let d := c.slots ⟨k.val / 32,by omega⟩
    d.val[k.val % 32]'(by rw [d.property]; omega)

theorem Cache.image_size (c : Cache) : c.image.length = 224 := by
  simp only [Cache.image,List.length_ofFn]

theorem select_image (c : Cache) (site : UInt32) : (select c site).image = c.image := rfl

theorem Cache.image_byte (c : Cache) (i : Fin 7) (j : Nat) (inside : j < 32) :
    c.image[32*i.val+j]? = (c.slots i).val[j]? := by
  have left : 32*i.val+j < c.image.length := by rw [image_size]; omega
  have right : j < (c.slots i).val.length := by rw [(c.slots i).property]; exact inside
  rw [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right]
  simp only [image,List.getElem_ofFn]
  congr 2
  · congr 2; apply Fin.ext; simp only; omega
  · omega

/-- A successful callback can change precisely the 32 addressed bytes.
Even invalidated neighboring rows retain their old contents. -/
theorem Cache.install_byte (c : Cache) (i : Fin 7) (d : Digest) (k : Nat) :
    (c.install i d).image[k]? =
      if 32*i.val ≤ k ∧ k < 32*i.val+32 then d.val[k-32*i.val]? else c.image[k]? := by
  by_cases inArray : k < 224
  · let j : Fin 7 := ⟨k/32,by omega⟩
    have pos : 32*j.val + k%32 = k := by unfold j; simp only; omega
    have within := Nat.mod_lt k (by decide : 0 < 32)
    have atRow (a : Cache) : a.image[k]? = (a.slots j).val[k%32]? := by
      simpa only [pos] using a.image_byte j _ within
    rw [atRow,atRow]
    simp only [install]
    split
    · rename_i eq
      rw [if_pos (by omega),show k-32*i.val = k%32 by omega]
    · rw [if_neg (by omega)]
  · rw [if_neg (by omega),List.getElem?_eq_none (by rw [image_size]; omega),
      List.getElem?_eq_none (by rw [image_size]; omega)]

end Sighash

namespace ResidentRegisters
open CellWrite VM Sighash

/-- Use the machine's digest array as the input block for this call.
The workspace and any separately allocated bank occupy blocks 0 and 1. -/
def digestPtr (i : Fin 7) : Pointer := ⟨2,32*i.val⟩

def digestSpan (i : Fin 7) : CellWrite.Span := ⟨some (digestPtr i),program.width⟩

theorem File.digest_row (f : File) (b : BatchCursor.Storage) (bankBytes : Nat)
    (a : BankStorage.Arena) (c : Cache) (i : Fin 7) :
    let m := (f.argument c.image).shared b bankBytes a
    (digestSpan i).valid m ∧ (digestSpan i).bytes m = (c.slots i).val := by
  intro m
  have separate : 2 ≠ b.origin.block := by rcases b.separated with h | h <;> simp [h]
  rw [digestSpan,digest_width]
  constructor
  · simp [CellWrite.Span.valid,m,File.shared,digestPtr,separate,File.argument,argumentMemory,
      Cache.image_size]
    omega
  · apply List.ext_getElem
    · simp [CellWrite.Span.bytes,readBytes,(c.slots i).property]
    · intro j _ lt
      have inside := lt
      rw [(c.slots i).property] at inside
      simp [CellWrite.Span.bytes,readBytes,Pointer.add,m,File.shared,digestPtr,separate,File.argument,
        argumentMemory,c.image_byte i j inside,List.getElem?_eq_getElem lt]

end ResidentRegisters
end RegScript.CSource
