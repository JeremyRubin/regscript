import Zstd.Huffman.HeaderCode
import Zstd.Huffman.SizesCode
import ZstdBlockPlain

/-! Splitting a packed header into two equally wide counts. For a
    three-, four- or five-byte header each field has 10, 14 or 18 bits.
    The first four header bits select the literal kind and format. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 100000

def decodedSize (w : Registers) (m : RAM) :=
  let n := codedWidth (byte w m)
  readLE m n (w 11) / 16 % 2^(4*n-2)

def encodedSize (w : Registers) (m : RAM) :=
  let n := codedWidth (byte w m)
  readLE m n (w 11) / 2^(4*n-2+4)

def codedData (w : Registers) (m : RAM) := w 11 + codedWidth (byte w m)
def codedLeft (w : Registers) (m : RAM) := w 12 - codedWidth (byte w m)

def codedCountRAM (w : Registers) (m : RAM) :=
  storeLE (tagMem w m) 4 (sp w+108) (decodedSize w m)

def codedRAM (w : Registers) (m : RAM) :=
  storeLE (storeLE (codedCountRAM w m) 8 (sp w+192) (codedData w m+encodedSize w m))
    8 (sp w+200) (codedLeft w m-encodedSize w m)

structure CodedSizes (w t : Registers) (m : RAM) : Prop extends Fixed w t where
  state : t 10 = w 10
  data : t 12 = codedData w m
  out : t 13 = w 13
  limit : t 14 = w 14
  mode : t 15 = kind (byte w m)
  form : t 19 = format (byte w m)
  count : t 8 = decodedSize w m
  size : t 23 = encodedSize w m
  next : t 9 = codedData w m+encodedSize w m
  len : t 18 = codedLeft w m-encodedSize w m
  positive : 0 < decodedSize w m
  fits : decodedSize w m ≤ w 14
  available : encodedSize w m ≤ codedLeft w m

theorem codedCountRAM.scratch (w : Registers) (m : RAM) : Scratch w m (codedCountRAM w m) :=
  (tagMem.scratch w m).store (by omega) (by omega) _

theorem codedRAM.scratch (w : Registers) (m : RAM) : Scratch w m (codedRAM w m) :=
  ((codedCountRAM.scratch w m).store (by omega) (by omega) _).store (by omega) (by omega) _

theorem decodedSize.bound (w : Registers) (m : RAM) : decodedSize w m < 2^18 := by
  have := codedWidth.bounds (byte w m)
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem encodedSize.bound (w : Registers) (m : RAM) : encodedSize w m < 2^18 := by
  have := codedWidth.bounds (byte w m)
  have bound := read_fits m (codedWidth (byte w m)) (w 11)
  simp only [encodedSize]
  rcases (show codedWidth (byte w m) = 3 ∨ codedWidth (byte w m) = 4 ∨
    codedWidth (byte w m) = 5 by omega) with eq|eq|eq <;> rw [eq] at bound ⊢ <;> omega

variable {w t : Registers} {m : RAM} {domain : Nat → Prop}

private theorem countEq (op : Alu) (t : Registers) :
    decodedRegs op t 8 = op.mask (op.right (t 17) 4)
      (op.xor (op.leftWord (op.plus 0 (2^64-1)) (t 6)) (2^64-1)) := rfl

private theorem checkEq (op : Alu) (t : Registers) :
    decodedRegs op t 6 = op.plus (decodedRegs op t 8) (2^64-1) := rfl

private theorem leftEq (op : Alu) (t : Registers) :
    encodedRegs op (decodedRegs op t) 6 = op.minus (t 12) (t 16) := rfl

private theorem sizeEq (op : Alu) (t : Registers) :
    encodedRegs op (decodedRegs op t) 23 = op.right (t 17) (op.join (t 5) 2 % 64) := rfl

theorem CodedHeader.count (hdr : CodedHeader w t m) :
    decodedRegs rv t 8 = decodedSize w m := by
  have := codedWidth.bounds (byte w m)
  have mask : rv.xor (rv.leftWord (2^64-1) (t 6)) (2^64-1) = 2^(t 6)-1 := by
    have small := hdr.bits
    exact (show ∀ i : Fin 19, rv.xor (rv.leftWord (2^64-1) i.val) (2^64-1) = 2 ^ i.val-1
      by decide +kernel) ⟨t 6,by omega⟩
  rw [countEq,show rv.plus 0 (2^64-1) = 2^64-1 from rfl,mask,hdr.bits,hdr.word]
  simp only [rv,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,decodedSize]

theorem CodedHeader.reject (hdr : CodedHeader w t m) (h : Input domain w) :
    decodedRegs rv t 6 ≥ t 14 ↔ decodedSize w m = 0 ∨ w 14 < decodedSize w m := by
  have := h.fits 14
  have := decodedSize.bound w m
  rw [checkEq,hdr.count,hdr.limit]
  change (decodedSize w m+(2^64-1))%2^64 ≥ w 14 ↔ _
  omega

theorem CodedHeader.left (hdr : CodedHeader w t m) (h : Input domain w)
    (room : codedWidth (byte w m) ≤ w 12) : encodedRegs rv (decodedRegs rv t) 6 = codedLeft w m := by
  rw [leftEq,hdr.len,hdr.width]
  exact subExact (h.fits 12) room

theorem CodedHeader.size (hdr : CodedHeader w t m) :
    encodedRegs rv (decodedRegs rv t) 23 = encodedSize w m := by
  have := codedWidth.bounds (byte w m)
  have shift : rv.join (4*codedWidth (byte w m)) 2 % 64 = 4*codedWidth (byte w m)-2+4 := by
    rcases (show codedWidth (byte w m) = 3 ∨ codedWidth (byte w m) = 4 ∨
      codedWidth (byte w m) = 5 by omega) with eq|eq|eq <;> rw [eq] <;> rfl
  rw [sizeEq,hdr.word,hdr.scaled,shift]
  exact Nat.shiftRight_eq_div_pow _ _

theorem decodedRegs.fixed (h : Fixed w t) : Fixed w (decodedRegs rv t) := by
  refine ⟨h.stack,?_⟩
  intro i quiet other free
  have same := h.kept i quiet other free
  have ne : i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 28 := by
    simp [volatile] at quiet; simp [slots] at free; omega
  simp only [decodedRegs,put,ne,↓reduceIte,same]

theorem encodedRegs.fixed (h : Fixed w t) : Fixed w (encodedRegs rv t) := by
  refine ⟨h.stack,?_⟩
  intro i quiet other free
  have same := h.kept i quiet other free
  have ne : i ≠ 6 ∧ i ≠ 12 ∧ i ≠ 23 := by
    simp [volatile] at quiet; simp [slots] at free; omega
  simp only [encodedRegs,put,ne,↓reduceIte,same]

theorem codedCursor.fixed (h : Fixed w t) : Fixed w (codedCursor rv t) := by
  refine ⟨h.stack,?_⟩
  intro i quiet other free
  have same := h.kept i quiet other free
  have ne : i ≠ 9 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 18 := by
    simp [volatile] at quiet; simp [slots] at free; omega
  simp only [codedCursor,put,ne,↓reduceIte,same]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
