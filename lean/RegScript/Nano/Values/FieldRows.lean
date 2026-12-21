import RegScript.Nano.Walk.Fields
import RegScript.Nano.Walk.Equal
import RegScript.CValueSlice

namespace RegScript.NanoBase.WalkFields
open OperandFrame CandidateProbe VM

theorem row_eq (xs : Bytes) (bounded : xs.length≤520) (data : Nat → Nat → Source n) (f : Frame n)
    (bit : ∀ i (hi : i<xs.length) j (_hj : j<8),(data i j).read f=xs[i].toNat.testBit j) :
    (fun k => (row xs.length data k).read f)=BankProgram.encodeValue 520 xs := by
  funext k
  by_cases live : k.val=0
  · simp [row,BankProgram.encodeValue,live,bounded,Source.read]
  by_cases header : k.val≤10
  · simp [row,BankProgram.encodeValue,live,header,Source.read]
  by_cases used : (k.val-11)/8<xs.length
  · simp only [row,BankProgram.encodeValue,live,header,if_false,used,if_true,List.getElem?_eq_getElem used,Option.getD_some]
    exact bit _ used _ (by omega)
  · simp [row,BankProgram.encodeValue,live,header,used,Source.read]

theorem outputBit (v size i k : Nat) (inside : i<size) (pin : k<8) :
    ((bigEndian v size)[i]'(by simpa using inside)).toNat.testBit k=v.testBit (8*(size-1-i)+k) := by
  rw [bigEndian_byte _ _ _ inside]
  change (BitVec.ofNat 8 (v >>> (8*(size-1-i)))).getLsbD k=_
  rw [BitVec.getLsbD_ofNat,Nat.testBit_shiftRight];simp [pin,Nat.add_comm]

theorem payloadBit (port : Layout Width m) (f : Frame m) (idx k : Nat) (inside : idx<(valueOf port f).length)
    (room : idx<520) (pin : k<8) :
    (payload port idx k).read f=(valueOf port f)[idx].toNat.testBit k := by
  rw [payload,dif_pos ⟨room,pin⟩]
  exact (WalkEqual.row_byte port f idx inside ⟨k,pin⟩ room).symm

theorem numericBit (side : Layout Width (Width+Width)) (f : Frame (Width+Width)) (size bit : Nat)
    (size_ : (valueOf side f).length=size) (room : size≤520) :
    (numeric side size bit).read f=(unsigned (valueOf side f)).testBit bit := by
  let x := valueOf side f
  rw [numeric]
  by_cases live : bit<8*size
  · rw [if_pos live,payloadBit _ _ _ _ (by omega) (by omega) (by omega)]
    have out := outputBit (unsigned x) size (size-1-bit/8) (bit%8) (by omega) (by omega)
    have round : bigEndian (unsigned x) size=x := size_ ▸ bigEndian_unsigned x
    rw [show 8*(size-1-(size-1-bit/8))+bit%8=bit by omega] at out
    simpa only [round] using out
  · rw [if_neg live]
    have hi : unsigned x<2^(8*size) := by rw [Nat.pow_mul,←size_];exact unsigned_lt x
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))).symm

end RegScript.NanoBase.WalkFields
