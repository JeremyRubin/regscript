import RegScript.Nano.Hashing.ChainSteps

namespace RegScript.NanoBase.WalkHashOps
open OperandFrame VM CandidateProbe

theorem indexBit_eq (w : Layout width m) (f : Frame m) (idx : Bytes)
    (value : valueOf ((data w).inside indexRow) f=idx) (fit : idx.length≤520) (bit : Nat) :
    (indexBit idx.length bit).read ((data w).get f)=(unsigned idx).testBit bit := by
  by_cases within : bit<8*idx.length
  · let pos := idx.length-1-bit/8
    let j : Fin 8 := ⟨bit%8,by omega⟩
    have h : pos<idx.length := by dsimp [pos];omega
    rw [indexBit,if_pos within]
    change (rowByte indexRow pos j).read ((data w).get f)=_
    rw [rowInput w indexRow f idx value fit pos h j]
    have word := addressBit (unsigned idx) idx.length pos j h
    simp only [bigEndian_unsigned] at word
    rw [word]
    congr 1;dsimp [pos,j];omega
  · rw [indexBit,if_neg within]
    have size : 256^idx.length=2^(8*idx.length) := (Nat.pow_mul 2 8 idx.length).symm
    have bounded := unsigned_lt idx
    rw [size] at bounded
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem address_eq (w : Layout width m) (f : Frame m) (pre idx payload : Bytes) (n level shift : Nat)
    (prefix_ : Prefix w f pre) (index : valueOf ((data w).inside indexRow) f=idx) (fit : idx.length≤520)
    (tail : Nat → Fin 8 → Source Data)
    (bytes : ∀ pos (inside : pos<payload.length) (j : Fin 8),(tail pos j).read ((data w).get f)=payload[pos].toBitVec.getLsbD j.val)
    (pos : Nat) (inside : pos<(pre++bigEndian level n++bigEndian (unsigned idx >>> shift) n++payload).length) (j : Fin 8) :
    (address pre.length idx.length n level shift tail pos j).read ((data w).get f)=
      (pre++bigEndian level n++bigEndian (unsigned idx >>> shift) n++payload)[pos].toBitVec.getLsbD j.val := by
  have len : ∀ v,(bigEndian v n).length=n := by intro v;simp [bigEndian]
  by_cases inPre : pos<pre.length
  · rw [address,if_pos inPre,List.getElem_append_left (by simp [len];omega),
      List.getElem_append_left (by simp [len];omega),List.getElem_append_left inPre]
    exact prefix_ pos inPre j
  by_cases inLevel : pos<pre.length+n
  · rw [address,if_neg inPre,if_pos inLevel,List.getElem_append_left (by simp [len];omega),
      List.getElem_append_left (by simp [len];omega),List.getElem_append_right (by omega),
      addressBit level n (pos-pre.length) j (by omega)]
    simp only [Source.read,show n-1-(pos-pre.length)=pre.length+n-1-pos by omega]
  by_cases inIndex : pos<pre.length+2*n
  · rw [address,if_neg inPre,if_neg inLevel,if_pos inIndex,List.getElem_append_left (by simp [len];omega),
      List.getElem_append_right (by simp [len];omega)]
    simp only [List.length_append,len]
    rw [addressBit (unsigned idx >>> shift) n (pos-(pre.length+n)) j (by omega),
      Nat.testBit_shiftRight,indexBit_eq w f idx index fit]
    congr 1;omega
  · rw [address,if_neg inPre,if_neg inLevel,if_neg inIndex,List.getElem_append_right (by simp [len];omega)]
    simp only [List.length_append,len,show pre.length+n+n=pre.length+2*n by omega,←Nat.sub_sub]
    exact bytes _ _ _

theorem children_eq (w : Layout width m) (f : Frame m) (xs ys : Bytes) (size : Nat) (swap : Bool)
    (x : valueOf ((data w).inside node) f=xs) (y : valueOf ((data w).inside temp) f=ys)
    (hx : xs.length=size) (hy : ys.length=size) (fit : size≤520)
    (pos : Nat) (inside : pos<(if swap then ys++xs else xs++ys).length) (j : Fin 8) :
    (children size swap pos j).read ((data w).get f)=(if swap then ys++xs else xs++ys)[pos].toBitVec.getLsbD j.val := by
  cases swap <;> simp only [Bool.false_eq_true,if_false,if_true,List.length_append] at inside ⊢
  all_goals by_cases first : pos<size
  · rw [children,if_pos first,List.getElem_append_left (by omega)]
    exact rowInput w node f xs x (by omega) pos (by omega) j
  · rw [children,if_neg first,List.getElem_append_right (by omega)]
    simp only [hx]
    exact rowInput w temp f ys y (by omega) _ (by omega) j
  · rw [children,if_pos first,List.getElem_append_left (by omega)]
    exact rowInput w temp f ys y (by omega) pos (by omega) j
  · rw [children,if_neg first,List.getElem_append_right (by omega)]
    simp only [hy]
    exact rowInput w node f xs x (by omega) _ (by omega) j

end RegScript.NanoBase.WalkHashOps
