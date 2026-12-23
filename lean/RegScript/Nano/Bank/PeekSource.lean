import RegScript.Nano.Bank.AgeMode
import RegScript.Nano.Meter.MeterCharge

namespace RegScript.NanoBase.WalkBank
open ReleaseMachine

def recorded (dst : Fin 15) (v : Bytes) (st : State) : State :=
  {st with registers := fun r => if r.val=dst.val then v else st.registers r}

theorem saveRegister (dst : Fin 15) (x : Bytes) (st : State) :
    ReleaseMachine.write dst.val x st=if x.length≤520 then some ((),recorded dst x st) else none := by
  have bound := dst.isLt
  by_cases fits : x.length≤520 <;> simp [ReleaseMachine.write,show dst.val≠15 by omega,bound,fits,guard,recorded] <;> rfl

private theorem peeked (id age : Nat) (st : State) (v : Bank) (has : st.banks[id]?=some v) :
    peek id age st=(BankStorage.peek v.values age).map (fun x => (x,st)) := by
  have first : bank id st=some (v,st) := by simp [bank,has]
  simp only [peek,bind,StateT.bind,first,Option.bind_some]
  cases BankStorage.peek v.values age <;> rfl

theorem copied (dst : Fin 15) (x : Bytes) (st : State) :
    (do debit (VM.units x.length); ReleaseMachine.write dst.val x : Op Unit) st=
      if x.length≤520 then (WalkMeter.chargeState st (VM.units x.length) 0).map (fun t => ((),recorded dst x t)) else none := by
  simp only [bind,StateT.bind,debit,WalkMeter.chargeState]
  by_cases fuel : VM.units x.length≤st.remaining
  · rw [if_pos fuel,Option.bind_some,saveRegister]
    split <;> rfl
  · rw [if_neg fuel,Option.bind_none];split <;> rfl

theorem peek_source (id : Nat) (v : Bank) (dst : Fin 15) (st : State) (kind : Nat) (ord : Option Nat)
    (age : Option (UInt8 × Nat)) (op : (if kind<160 then (kind-64)/16 else kind-160)=0) (has : st.banks[id]?=some v) :
    (bankOp ord dst.val kind id age st).map Prod.snd =
      (age.bind (fun item => selectedAge st.registers ord item.1 item.2)).bind fun n =>
        (BankStorage.peek v.values n).bind (fun x => if x.length≤520 then
          (WalkMeter.chargeState st (VM.units x.length) 0).map (recorded dst x) else none) := by
  have count : bankCount id st=some (v.values.length,st) := by
    change ((bank id st).bind fun q => some (q.1.values.length,q.2))=_
    rw [show bank id st=some (v,st) by simp [bank,has]];rfl
  have ordinary : (kind == 0xa2) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    subst kind
    contradiction
  simp only [bankOp,ordinary,Bool.false_and,Bool.false_eq_true,if_false,dst.isLt,guard,if_true,bind,StateT.bind,pure,StateT.pure,Option.bind_some,count,op]
  cases age with
  | none => rfl
  | some item =>
    obtain ⟨tag,far⟩ := item
    change (((bankAge ord tag far st).bind (fun q =>
      (readBank id q.1 q.2).bind (fun p => ReleaseMachine.write dst.val p.1 p.2))).map Prod.snd)=_
    rw [sourceAge]
    cases which : selectedAge st.registers ord tag far with
    | none => simp [which]
    | some n =>
      simp only [Option.map_some,Option.bind_some,which,readBank,bind,StateT.bind,peeked id n st v has]
      cases seen : BankStorage.peek v.values n with
      | none => rfl
      | some x =>
        simp only [Option.map_some,Option.bind_some]
        change _=((if x.length≤520 then (WalkMeter.chargeState st (VM.units x.length) 0).map (recorded dst x) else none))
        by_cases fuel : VM.units x.length≤st.remaining <;> by_cases size : x.length≤520 <;>
          simp [debit,WalkMeter.chargeState,fuel,size,saveRegister,WalkMeter.paid,pure,StateT.pure]

end RegScript.NanoBase.WalkBank
