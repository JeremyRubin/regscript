import RegScript.Nano.Values.SumCircuit

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkSum
open CandidateProbe OperandFrame ControlBranch

private theorem saved (p : Layout a m) (q : Layout b m) (sep : before p q) (f : Frame m) (v : Frame b) :
    p.get (q.put f v)=p.get f := funext fun j => by simp only [Layout.get,Layout.put,sep j]

theorem one_eq (r : Layout Width m) (w : Layout width m) (apart : before r w) (i : Nat) (p b : UInt8) (acc : Nat)
    (f : Frame m) (prev : (bits ((sum w).get f)).toNat=acc) (piv : bits ((pivot w).get f)=p.toBitVec)
    (byte : (valueOf r f)[i]?=some b) (bounded : i<520) (room : addDistance acc p b<2^16) :
    ∃ g,(∀ tail,eval (one r w i tail) f=eval tail g) ∧
      (bits ((sum w).get g)).toNat=addDistance acc p b ∧ bits ((pivot w).get g)=p.toBitVec ∧
      ∀ j,w.localPin j=none → g j=f j := by
  let pins := fun k : Fin 8 => if h : 11+8*i+k.val<Width then (Source.pin ⟨11+8*i+k.val,h⟩ : Source Width) else .literal false
  let word := fun k => (pins k).read (r.get f)
  let loaded := (value w).put f word
  have sep : before r (value w) := outside_embedding _ _ _ (outside_embedding _ _ _ apart)
  have read := Layout.load_all r (value w) sep pins f
  have inside : i<(valueOf r f).length := by
    by_cases h : i<(valueOf r f).length
    · exact h
    · rw [List.getElem?_eq_none (by omega)] at byte;contradiction
  have exactByte : (valueOf r f)[i]=b := by simpa only [List.getElem?_eq_getElem inside,Option.some.injEq] using byte
  have word_ : bits ((value w).get loaded)=b.toBitVec := by
    rw [show (value w).get loaded=word from Layout.get_put ..]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have pos : 11+8*i+j<Width := by change _<4171;omega
    rw [bits_at _ ⟨j,hj⟩,←exactByte,WalkEqual.row_byte r f i inside ⟨j,hj⟩ bounded]
    simp [word,pins,pos,Source.read,Layout.get]
  have prev' := (congrArg (fun fr => (bits fr).toNat) (saved _ _ (sumValue w) f word)).trans prev
  have piv' := (congrArg bits (saved _ _ (pivotValue w) f word)).trans piv
  obtain ⟨g,ran,total,keepP,keep⟩ := stepNat w loaded acc p b prev' word_ piv' room
  refine ⟨g,?_,total,(congrArg bits keepP).trans piv',?_⟩
  · intro tail
    change ((run (r.load (value w) pins (List.finRange 8)) f).bind (run (step w))).bind (eval tail)=_
    rw [read,Option.bind_some,show run (step w) ((value w).put f word)=some g from ran,Option.bind_some]
  · intro j off
    rw [keep j off]
    simp [loaded,Layout.put,value,packet,Layout.inside,off]

theorem boundedDistance (acc : Nat) (p b : UInt8) : addDistance acc p b≤acc+255 := by
  have := b.toNat_lt;have := p.toNat_lt;unfold addDistance;omega

/-- The sequence of live source bytes is folded in wire order. No
intermediate can wrap when the source holds at most 64 bytes. -/
theorem fold_eq (r : Layout Width m) (w : Layout width m) (apart : before r w) (p : UInt8)
    (xs : Bytes) (at_ acc : Nat) (f : Frame m) (prev : (bits ((sum w).get f)).toNat=acc)
    (piv : bits ((pivot w).get f)=p.toBitVec) (suffix_ : (valueOf r f).drop at_=xs)
    (fits : at_+xs.length≤520) (room : acc+255*xs.length<2^16) :
    ∃ g,(∀ tail,eval ((List.range' at_ xs.length).foldr (one r w) tail) f=eval tail g) ∧
      (bits ((sum w).get g)).toNat=xs.foldl (fun n b => addDistance n p b) acc ∧
      ∀ j,w.localPin j=none → g j=f j := by
  induction xs generalizing at_ acc f with
  | nil => exact ⟨f,fun _ => rfl,prev,fun _ _ => rfl⟩
  | cons b bs ih =>
    have head : (valueOf r f)[at_]?=some b := by
      have h := congrArg (fun l : Bytes => l[0]?) suffix_
      simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using h
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at fits room
    have bound := boundedDistance acc p b
    obtain ⟨g,one_,next,piv',keep⟩ := one_eq r w apart at_ p b acc f prev piv head (by omega) (by omega)
    have input : valueOf r g=valueOf r f :=
      congrArg (BankProgram.decodeRow 520) (funext fun k => keep _ (apart k))
    have later : (valueOf r g).drop (at_+1)=bs := by
      rw [input,←List.drop_drop,suffix_];rfl
    obtain ⟨last,steps,added,rest⟩ := ih (at_+1) _ g next piv' later (by omega) (by omega)
    refine ⟨last,?_,added,fun j off => (rest j off).trans (keep j off)⟩
    intro tail
    rw [List.length_cons,List.range'_succ,List.foldr_cons,one_]
    exact steps tail

end RegScript.NanoBase.WalkSum
