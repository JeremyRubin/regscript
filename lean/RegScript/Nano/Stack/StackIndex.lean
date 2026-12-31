import RegScript.Nano.Walk.Stack
import RegScript.Nano.Bank.AgeWord

namespace RegScript.NanoBase.WalkStack
open CandidateProbe OperandFrame ControlBranch ReleaseMachine

private theorem word (pins : Fin n → Fin m) (cap : Nat) (next : Nat → Plan m) (f : Frame m) :
    eval (.word pins cap next) f=if number f pins≤cap then eval (next (number f pins)) f else none := rfl

private theorem singleton (r : Layout Width m) (f : Frame m) (v : UInt8) (bytes : valueOf r f=[v]) :
    number f (fun i : Fin 8 => r.pin ⟨11+i.val,by have := i.isLt;change _<4171;omega⟩)=v.toNat := by
  unfold number
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bits_at _ ⟨i,hi⟩]
  have at_ := WalkEqual.row_byte r f 0 (by simp [bytes]) ⟨i,hi⟩ (by decide)
  simpa only [bytes,List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero] using at_.symm

private theorem amount (bs : Bytes) (bounded : VM.unsigned bs<2^64) : (VM.unsigned bs).toUInt64.toNat=VM.unsigned bs :=
  Nat.mod_eq_of_lt bounded

/-- Interpret the same source-selector-dependent integer as readNumber:
the short literal and zero selectors, current ordinal, and eight-byte
little-endian register or bank values. -/
theorem index_eq (r : Layout Width m) (tag : UInt8) (limit : Nat) (next : Nat → Plan m) (f : Frame m)
    (st t : State) (ord : Option Nat) (x : Bytes) (seen : ReleaseMachine.source ord tag st=some (x,t))
    (value : valueOf r f=x) (room : 255≤limit) :
    eval (index r tag.toNat limit next) f=
      (ReleaseWords.numeric tag x).bind fun age => if age.toNat≤limit then eval (next age.toNat) f else none := by
  have tagBound := tag.toNat_lt
  by_cases literal : 16≤tag.toNat ∧ tag.toNat<32
  · have low : ¬tag.toNat<15 := by omega
    have data : x=[(tag.toNat-16).toUInt8] := by
      simp [ReleaseMachine.source,dif_neg low,if_pos literal,pure,StateT.pure] at seen
      exact seen.1.symm
    rw [index,if_pos literal,data]
    have small : (tag.toNat-16).toUInt8.toNat=tag.toNat-16 := UInt8.toNat_ofNat_of_lt' (by change _<256;omega)
    have zero : ¬(32≤tag.toNat ∧ tag.toNat<48) := by omega
    simp [ReleaseWords.numeric,show ¬(tag.toNat<15 ∨ 64≤tag.toNat ∧ tag.toNat<128) by omega,zero,guard,VM.unsigned,small,
      show (tag.toNat-16).toUInt64.toNat=tag.toNat-16 from Nat.mod_eq_of_lt (by omega),show tag.toNat-16≤limit by omega]
  · by_cases zeros : 32≤tag.toNat ∧ tag.toNat<48
    · rw [index,if_neg literal,if_pos zeros]
      simp [ReleaseWords.numeric,show ¬(tag.toNat<15 ∨ 64≤tag.toNat ∧ tag.toNat<128) by omega,zeros]
    · by_cases current : tag.toNat=48
      · cases which : ord with
        | none =>
          simp only [ReleaseMachine.source,current,which] at seen
          change none=some (x,t) at seen;contradiction
        | some n =>
          have data : [(n.toUInt8)]=x := by
            simp only [ReleaseMachine.source,current,which] at seen
            change some ([n.toUInt8],st)=some (x,t) at seen
            exact congrArg Prod.fst (Option.some.inj seen)
          rw [index,if_neg literal,if_neg zeros,if_pos current,word,singleton r f _ (value.trans data.symm),←data]
          have fits : n.toUInt8.toNat≤limit := by have := n.toUInt8.toNat_lt;omega
          have mod_ : n%256%18446744073709551616=n%256 := Nat.mod_eq_of_lt (by omega)
          simp [ReleaseWords.numeric,current,guard,VM.unsigned,mod_]

      · have good : tag.toNat<15 ∨ 64≤tag.toNat ∧ tag.toNat<128 := by
          by_cases reg : tag.toNat<15
          · exact .inl reg
          · right
            by_cases ok : 64≤tag.toNat ∧ tag.toNat<128
            · exact ok
            · simp [ReleaseMachine.source,dif_neg reg,literal,zeros,current,ok,guard,bind,StateT.bind] at seen
              change none=some (x,t) at seen;contradiction
        rw [index,if_neg literal,if_neg zeros,if_neg current,word,value_length,value]
        by_cases len : x.length=8
        · rw [if_pos (by omega),if_pos len,word,WalkBank.wordPins_value r f (value ▸ len),value]
          have bound : VM.unsigned x.reverse<2^64 := by simpa only [List.length_reverse,len] using VM.unsigned_lt x.reverse
          simp [ReleaseWords.numeric,good,len,guard,amount x.reverse bound]
        · simp [ReleaseWords.numeric,good,len,guard]
          split <;>rfl

end RegScript.NanoBase.WalkStack
