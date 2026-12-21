import RegScript.Nano.Signature.Rows

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkCurve
open CandidateProbe OperandFrame ControlBranch

private theorem selectWord (t : Layout width m) (f : Frame m) (n : Nat) (fit : n≤67) (bits : (mode t).get f=fun i => n.testBit i.val)
    (k : Nat → Plan m) : eval (.word (mode t).pin 67 k) f=eval (k n) f := by
  have eq := number_of f (mode t).pin n (by omega) (congrFun bits)
  change (if number f (mode t).pin≤67 then eval (k (number f (mode t).pin)) f else none)=_
  rw [eq,if_pos fit]

theorem selectedDomain (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs) (fee : Nat → Body m)
    (dst : Nat) (f : Frame m) (d : VM.Domain) (stored : Stored t f d) :
    let (w,charge) := VM.schnorrParams d
    ∃ (sh : CurveSignature.Shape) (fields : List (BytePins m)) (fit : w≤66),
      charge<2^32 ∧ (∀ g,t.get g=t.get f → CurvePorts.inShape sh (fields.map (octet g))=d) ∧
      eval (selected st t short fee dst) f=eval (verify st t short fee dst sh fields w charge fit) f := by
  cases d with
  | named id =>
    have ids : id=0 ∨ id=1 := by apply Or.imp (fun e => Fin.ext e) (fun e => Fin.ext e); have := id.isLt;omega
    rcases ids with rfl|rfl
    · refine ⟨.named 0,[],by decide,by decide,fun _ _ => rfl,?_⟩
      rw [selected,selectWord t f 0 (by decide) stored];rfl
    · refine ⟨.named 1,[],by decide,by decide,fun _ _ => rfl,?_⟩
      rw [selected,selectWord t f 1 (by decide) stored];rfl
  | explicit w xs =>
    obtain ⟨fit,pos,tag,params⟩ := stored
    refine ⟨.explicit w,fieldPins t w fit,fit,?_,?_,?_⟩
    · have a : VM.units w≤9 := by unfold VM.units;omega
      have b : (w+3)/4≤17 := by omega
      have a2 := Nat.mul_le_mul a a;have b2 := Nat.mul_le_mul b b
      have one := Nat.mul_le_mul (show 10*w+4≤664 by omega) a2
      have two := Nat.mul_le_mul fit (show 50+4*((w+3)/4*((w+3)/4))≤1206 by omega)
      simp only [Nat.pow_two];omega
    · intro g same
      have read (i : Fin (6*66*8)) : g ((parameters t).pin i)=f ((parameters t).pin i) :=
        congrFun same ((Layout.slice 8 (by decide) : Layout (6*66*8) width).pin i)
      apply congrArg (VM.Domain.explicit w);rw [observed,params]
      apply congrArg List.ofFn;funext j;apply UInt8.toBitVec_inj.mp;apply congrArg bits;funext bit
      exact read _
    · rw [selected,selectWord t f (w+1) (by omega) tag,dif_neg (by omega)]
      simp only [Nat.add_sub_cancel,dif_pos fit];rfl

end RegScript.NanoBase.WalkCurve
