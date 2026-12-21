import RegScript.RV.Copy.Append

namespace RegScript.RVCopyLiterals
open RV64 Zstd

/-- Each iteration writes a destination prefix and the remaining
bit count. Neither may disturb future lookups or window loads. -/
structure Window (m : RAM) (tree : Huffman) (input : ByteArray)
    (ptr base f work dst count left : Nat) : Prop where
  filled : Filled tree
  record : ptr+28 ≤ 2^64
  buffer : base+input.size ≤ 2^64
  backed : left ≤ 8*input.size
  fits : left < 2^31
  bounded : count < 2^31
  header : f+12 ≤ 2^64
  space : work+9216 ≤ 2^64
  room : dst+count < 2^64
  frameAway : dst+count ≤ f ∨ f+12 ≤ dst
  tableAway : dst+count ≤ work+5120 ∨ work+9216 ≤ dst
  recordAway : dst+count ≤ ptr+16 ∨ ptr+28 ≤ dst
  inputAway : dst+count ≤ base ∨ base+input.size ≤ dst
  frameSafe : ptr+28 ≤ f ∨ f+12 ≤ ptr+24
  tableSafe : ptr+28 ≤ work+5120 ∨ work+9216 ≤ ptr+24
  inputSafe : ptr+28 ≤ base ∨ base+input.size ≤ ptr+24
  address : readLE m 8 (ptr+16) = base
  remaining : readLE m 4 (ptr+24) = left
  data : ∀ i < input.size, (m (base+i)).toNat = byteAt input i
  logAt : readLE m 4 (f+8) = tree.log
  workAt : readLE m 8 f = work
  stored : TableAt m work tree

def Outside (ptr dst count p : Nat) :=
  (p < dst ∨ dst+count ≤ p) ∧ (p < ptr+24 ∨ ptr+28 ≤ p)

theorem Window.advance {m after : RAM} {tree : Huffman} {input : ByteArray}
    {ptr base f work dst count left n used : Nat}
    (w : Window m tree input ptr base f work dst count left)
    (step : n ≤ count) (outside : ∀ p, p < dst ∨ dst+n ≤ p → after p = m p) :
    Window (storeLE after 4 (ptr+24) (left-used)) tree input ptr base f work
      (dst+n) (count-n) (left-used) := by
  have addr := w.recordAway
  have source := w.inputAway
  have frame := w.frameAway
  have table := w.tableAway
  have frameSafe := w.frameSafe
  have tableSafe := w.tableSafe
  have inputSafe := w.inputSafe
  have small := w.fits
  have same (p : Nat) (hp : Outside ptr dst n p) :
      storeLE after 4 (ptr+24) (left-used) p = m p := by
    rw [store_outside _ _ _ _ _ hp.2, outside p hp.1]
  refine ⟨w.filled, w.record, w.buffer, Nat.le_trans (Nat.sub_le _ _) w.backed, by omega,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.bounded, w.header, w.space,
    by have := w.room; omega, by omega, by omega, by omega, by omega, frameSafe, tableSafe,
    inputSafe, ?_, read_store _ _ _ _ (by omega), ?_, ?_, ?_, ?_⟩
  · exact (read_same _ _ (fun p _ _ => same p (by unfold Outside; omega))).trans w.address
  · intro i hi
    rw [same _ (by unfold Outside; omega), w.data i hi]
  · exact (read_same _ _ (fun p _ _ => same p (by unfold Outside; omega))).trans w.logAt
  · exact (read_same _ _ (fun p _ _ => same p (by unfold Outside; omega))).trans w.workAt
  · exact w.stored.same w.filled (fun p _ _ => same p (by unfold Outside; omega))

structure AtGroup (s : Registers) (ptr f dst count left : Nat) : Prop where
  pos : s 5 = ptr
  pending : s 6 = count
  cursor : s 7 = sx 32 left
  frame : s 11 = f
  target : s 12 = dst
  small : s 13 = 63
  bits : s 14 = 64
  offset : s 15 = 4096
  width : s 16 = 8

def PreservesGroup (s t : Registers) :=
  ∀ i, i ∉ [6,7,12,18,19,20,21,28,29,30,31] → t i = s i

theorem AtGroup.next {s t : Registers} {ptr f dst count left d c b : Nat}
    (start : AtGroup s ptr f dst count left) (keep : PreservesGroup s t)
    (out : t 12 = d) (len : t 6 = c) (bits : t 7 = sx 32 b) : AtGroup t ptr f d c b :=
  ⟨(keep 5 (by decide)).trans start.pos, len, bits, (keep 11 (by decide)).trans start.frame, out,
    (keep 13 (by decide)).trans start.small, (keep 14 (by decide)).trans start.bits,
    (keep 15 (by decide)).trans start.offset, (keep 16 (by decide)).trans start.width⟩

end RegScript.RVCopyLiterals
