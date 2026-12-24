import RegScript.Nano.Curve.Load
import RegScript.Nano.Walk.Equal

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkCurve
open OperandFrame ControlBranch CandidateProbe

theorem operandBytes (r : Layout Width m) (n : Nat) (fit : n≤520) (f : Frame m) (size : (valueOf r f).length=n) :
    (operandPins r n fit).map (octet f)=valueOf r f := by
  apply List.ext_getElem (by simp [operandPins,size]);intro i _ hi
  simp only [operandPins,List.getElem_map,List.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp;apply BitVec.eq_of_getLsbD_eq
  intro k hk
  exact (bits_at _ ⟨k,hk⟩).trans (WalkEqual.row_byte r f i hi ⟨k,hk⟩ (by omega)).symm

private theorem requireLength (r : Layout Width m) (n : Nat) (next : Plan m) (f : Frame m) :
    eval (.word (rowSize r.pin) n (fun k => if k≠n then WalkValue.fail else next)) f=
      if (valueOf r f).length=n then eval next f else none := by
  change (if number f (rowSize r.pin)≤n then eval (if number f (rowSize r.pin)≠n then WalkValue.fail else next) f else none)=_
  rw [value_length]
  by_cases size : (valueOf r f).length=n
  · simp [size]
  · by_cases bounded : (valueOf r f).length≤n <;> simp [size,bounded,WalkValue.fail,eval,run]

private def tagFrame (r : Layout Width m) (f : Frame m) (v : Bool) : Frame m :=
  fun i => if i=r.pin live then v else f i

private theorem booleanStep (r : Layout Width m) (v : Bool) (f : Frame m) :
    run (boolean r v) (tagFrame r f v)=some (r.put f (BankProgram.encodeValue 520 (ReleaseWords.predicate v))) := by
  rw [boolean,Layout.link_eq,Product.constant_eq];apply congrArg some
  funext j;by_cases here : j=r.pin live
  · subst j;simp [Layout.put,r.read_pin]
  · simp [Layout.put,tagFrame,here]

private theorem commitVerdict (r : Layout Width m) (f : Frame m) (v : Bool) :
    eval (.branch (r.pin live) (.action (boolean r true)) (.action (boolean r false))) (tagFrame r f v)=
      some (r.put f (BankProgram.encodeValue 520 (ReleaseWords.predicate v))) := by
  have flag : tagFrame r f v (r.pin live)=v := by simp [tagFrame]
  cases v <;> simp only [eval,flag,Bool.false_eq_true,if_false,if_true] <;> exact booleanStep ..

theorem verified (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs) (fee : Nat → Body m)
    (dst : Nat) (sh : CurveSignature.Shape) (fields : List (BytePins m)) (w cost : Nat) (fit : w≤66) (f : Frame m) :
    let pk := argument t 0
    let sig := argument t 1
    let msg := argument t 2
    let sized := fun g => (valueOf pk g).length=w ∧ (valueOf sig g).length=2*w ∧ (valueOf msg g).length=32
    (∀ g,run (fee cost) f=some g → sized f → sized g) →
    eval (verify st t short fee dst sh fields w cost fit) f=
      if sized f then (run (fee cost) f).bind (fun g =>
        let d := CurvePorts.inShape sh (fields.map (octet g))
        let v := VM.Schnorr.verify Hash.sha256 d (valueOf pk g) (valueOf sig g) (valueOf msg g)
        eval (WalkValue.write st pk (by omega) dst) (pk.put g (BankProgram.encodeValue 520 (ReleaseWords.predicate v))))
      else none := by
  dsimp only
  intro preserved
  rw [verify,requireLength]
  by_cases one : (valueOf (argument t 0) f).length=w
  · rw [if_pos one,requireLength]
    by_cases two : (valueOf (argument t 1) f).length=2*w
    · rw [if_pos two,requireLength]
      by_cases three : (valueOf (argument t 2) f).length=32
      · rw [if_pos three,if_pos ⟨one,two,three⟩]
        change (run (fee cost) f).bind _=(run (fee cost) f).bind _
        cases ran : run (fee cost) f with
        | none => rfl
        | some g =>
          obtain ⟨a,b,c⟩ := preserved g ran ⟨one,two,three⟩
          simp only [Option.bind_some];change ((CurvePorts.signature _ _ _ _ _ _ _).evaluate g).bind _ = _
          rw [CurvePorts.signature_result,operandBytes _ _ _ _ a,operandBytes _ _ _ _ b,operandBytes _ _ _ _ c]
          let v := VM.Schnorr.verify Hash.sha256 (CurvePorts.inShape sh (fields.map (octet g)))
            (valueOf (argument t 0) g) (valueOf (argument t 1) g) (valueOf (argument t 2) g)
          let pk := argument t 0
          cases verdict : v with
          | true =>
            rw [show VM.Schnorr.verify _ _ _ _ _=true from verdict,if_pos rfl]
            change (eval (.branch (pk.pin live) (.action (boolean pk true)) (.action (boolean pk false))) (tagFrame pk g true)).bind _=_
            rw [commitVerdict];rfl
          | false =>
            rw [show VM.Schnorr.verify _ _ _ _ _=false from verdict,if_neg (by decide)]
            change (eval (.branch (pk.pin live) (.action (boolean pk true)) (.action (boolean pk false))) (tagFrame pk g false)).bind _=_
            rw [commitVerdict];rfl
      · simp only [three,and_false,if_false]
    · simp only [two,false_and,and_false,if_false]
  · simp only [one,false_and,if_false]

end RegScript.NanoBase.WalkCurve
