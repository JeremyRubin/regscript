import RegScript.Nano.Values.FieldRows

namespace RegScript.NanoBase.WalkFields
open OperandFrame CandidateProbe VM

theorem digitBit (f : Frame (Width+Width)) (size offset bits out i j : Nat)
    (size_ : (valueOf left f).length=size) (room : size≤520) (fits : offset+bits≤8*size) :
    (digit size offset bits out i j).read f=
      (field (unsigned (valueOf left f)) (8*size) offset bits).testBit (outputNumber out i j) := by
  let z := outputNumber out i j
  rw [digit]
  change Source.read f (if z<bits then _ else _) = _
  simp only [field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases yes : z<bits
  · have inside : 8*size-offset-bits+z<8*size := by omega
    have value := numericBit left f size (8*size-offset-bits+z) size_ room
    rw [numeric,if_pos inside] at value
    rw [if_pos yes,value]
    change _=(decide (z<bits) && _)
    simp [yes,Nat.sub_sub];rfl
  · rw [if_neg yes]
    change false=(decide (z<bits) && _)
    simp [yes]

theorem sliced_eq (f : Frame (Width+Width)) (size offset bits out : Nat)
    (size_ : (valueOf left f).length=size) (room : size≤520) (fits : offset+bits≤8*size) (outRoom : out≤520) :
    (fun k => (sliced size offset bits out k).read f)=
      BankProgram.encodeValue 520 (bigEndian (field (unsigned (valueOf left f)) (8*size) offset bits) out) := by
  let v := field (unsigned (valueOf left f)) (8*size) offset bits
  have n : (bigEndian v out).length=out := by simp [bigEndian]
  change (fun k => (row out (digit size offset bits out) k).read f)=BankProgram.encodeValue 520 (bigEndian v out)
  rw [←n] at outRoom
  have eq := row_eq (bigEndian v out) outRoom (digit size offset bits out) f (fun i hi j hj =>
    (digitBit f size offset bits out i j size_ room fits).trans (outputBit v out i j (n ▸ hi) hj).symm)
  rwa [n] at eq

theorem digits_eq (f : Frame (Width+Width)) (size off bits count : Nat)
    (size_ : (valueOf left f).length=size) (room : size≤520) (fits : off+bits*count≤8*size) (outRoom : count≤520) :
    (fun k => (digits size off bits count k).read f)=BankProgram.encodeValue 520 ((List.range count).map
      fun i => (field (unsigned (valueOf left f)) (8*size) (off+i*bits) bits).toUInt8) := by
  let xs := (List.range count).map fun i => (field (unsigned (valueOf left f)) (8*size) (off+i*bits) bits).toUInt8
  have length : xs.length=count := by simp [xs]
  change (fun k => (row count _ k).read f)=BankProgram.encodeValue 520 xs
  rw [←length]
  apply row_eq xs (length ▸ outRoom) _ f
  intro i hi j hj
  have last := Nat.mul_le_mul_left bits (show i+1≤count by omega)
  have at_ := digitBit f size (off+bits*i) bits 1 0 j size_ room (by rw [Nat.mul_add] at last;omega)
  change (digit size (off+bits*i) bits 1 0 j).read f=_
  rw [at_];simp only [xs,List.getElem_map,List.getElem_range,outputNumber,Nat.reduceSub,Nat.mul_zero,Nat.zero_add,UInt8.toNat_ofNat']
  rw [Nat.testBit_mod_two_pow]
  simp [hj,Nat.mul_comm]

end RegScript.NanoBase.WalkFields
