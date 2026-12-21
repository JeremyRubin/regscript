import RegScript.Nano.Segments.LiteralSource
import RegScript.Nano.Transaction.TimelockNumber
import RegScript.CValueSlice

set_option maxRecDepth 4096
namespace RegScript.NanoBase.WalkPayload
open CandidateProbe OperandFrame ControlBranch VM

theorem littleRow (pins : UlebSelect.BytePins n) (f : Frame n) (pc : Nat) (xs : Bytes)
    (encoded : UlebSelect.Encoded (fun i => pins (pc+i)) f xs) :
    (fun j => (littleWord pins pc xs.length j).read f)=BankProgram.encodeValue 520 (ReleaseWords.word (littleEndian xs)) := by
  funext j
  let byte := (j.val-11)/8
  let bit := (j.val-11)%8
  have bitRoom : bit<8 := Nat.mod_lt _ (by decide)
  have length (x : Nat) : (ReleaseWords.word x).length=8 := by simp [ReleaseWords.word,bigEndian]
  have digit (x : Nat) (b : Nat) (small : b<8) :
      (((ReleaseWords.word x)[b]?).getD 0).toNat.testBit bit=x.testBit (8*(7-b)+bit) := by
    rw [List.getElem?_eq_getElem (by rw [length];exact small),Option.getD_some]
    have read := congrArg (fun y : UInt8 => y.toNat.testBit bit) (bigEndian_byte x 8 b small)
    apply Eq.trans read
    change (BitVec.ofNat 8 (x >>> (8*(7-b)))).getLsbD bit=_
    rw [BitVec.getLsbD_ofNat,Nat.testBit_shiftRight];simp [bitRoom]
  by_cases body : 11≤j.val
  · have marker : j.val≠0 := by omega
    have head : ¬j.val≤10 := by omega
    change ((if 11≤j.val ∧ byte<8 ∧ 7-byte<xs.length then .pin (pins (pc+(7-byte)) ⟨bit,bitRoom⟩)
            else constant (ReleaseWords.word 0) j) : Source n).read f=_
    by_cases live : byte<8
    · have packed (x : Nat) : BankProgram.encodeValue 520 (ReleaseWords.word x) j=x.testBit (8*(7-byte)+bit) := by
        simp only [BankProgram.encodeValue,marker,head,if_false];exact digit x byte live
      rw [packed]
      by_cases present : 7-byte<xs.length
      · rw [if_pos ⟨body,live,present⟩]
        change f (pins (pc+(7-byte)) ⟨bit,bitRoom⟩)=_
        rw [encoded _ present ⟨bit,bitRoom⟩,TimelockCompare.little_bit xs _ (by omega)]
        have byte_ : (8*(7-byte)+bit)/8=7-byte := by omega
        have bit_ : (8*(7-byte)+bit)%8=bit := by omega
        simp only [byte_,bit_];rfl
      · rw [if_neg (by simp [present])]
        change BankProgram.encodeValue 520 (ReleaseWords.word 0) j=_
        rw [packed,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (TimelockCompare.little_lt xs)
          (Nat.pow_le_pow_right (by decide) (by omega : 8*xs.length≤8*(7-byte)+bit)))]
        simp
    · have beyond (x : Nat) : BankProgram.encodeValue 520 (ReleaseWords.word x) j=false := by
        simp only [BankProgram.encodeValue,marker,head,if_false]
        rw [List.getElem?_eq_none (by rw [length];change 8≤byte;omega)];simp
      rw [if_neg (by simp [live]),beyond]
      exact beyond 0
  · have head : j.val≤10 := by omega
    simp only [littleWord,body,false_and,if_false,constant,Source.read,BankProgram.encodeValue,length,head,if_true]

theorem unsignedReverse (xs : Bytes) : unsigned xs.reverse=littleEndian xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change _=b.toNat+256*littleEndian bs
    rw [←ih];simp [unsigned,List.reverse_cons,List.foldl_append,Nat.mul_comm,Nat.add_comm]

end RegScript.NanoBase.WalkPayload
