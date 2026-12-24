import RegScript.Nano.Bank.PushPaid
import RegScript.Nano.Meter.MeterCharge

namespace RegScript.NanoBase.WalkBank
open ReleaseMachine

def nextValues (v : Bank) (x : Bytes) := (if v.values.length<v.shape.capacity then v.values else v.values.drop 1)++[x]

def inserted (id : Nat) (v : Bank) (x : Bytes) (st : State) :=
  {st with banks:=st.banks.set id {v with values:=nextValues v x}}

theorem registerSource (ord : Option Nat) (dst : Fin 15) (st : State) :
    source ord dst.val.toUInt8 st=some (st.registers dst,st) := by
  have small := dst.isLt
  have exact_ : dst.val.toUInt8.toNat=dst.val := UInt8.toNat_ofNat_of_lt' (by change dst.val<256;omega)
  simp only [source,exact_,dif_pos small];rfl

theorem pushValue (id : Nat) (v : Bank) (x : Bytes) (st : State) (overwrite : Bool)
    (has : st.banks[id]?=some v) :
    ReleaseMachine.push id overwrite x st=
      if v.shape.accepts x && (overwrite || v.values.length<v.shape.capacity) then some ((),inserted id v x st) else none := by
  have got : bank id st=some (v,st) := by simp [bank,has]
  simp only [ReleaseMachine.push,bind,StateT.bind,got,Option.bind_some]
  cases accepted : v.shape.accepts x && (overwrite || v.values.length<v.shape.capacity)
  · have reject : BankStorage.push v.shape overwrite x v.values=none := by simp [BankStorage.push,accepted,guard]
    rw [if_neg (by decide),reject];rfl
  · have yes : BankStorage.push v.shape overwrite x v.values=some (nextValues v x) := by simp [BankStorage.push,accepted,guard,nextValues]
    rw [if_pos rfl,yes];rfl

theorem push_source (id : Nat) (v : Bank) (dst : Fin 15) (st : State) (kind : Nat) (ord : Option Nat)
    (age : Option ReleaseControl.BankAge) (op : (if kind<160 then (kind-64)/16 else kind-160)=if overwrite then 1 else 2)
    (bounded : id < 64) (has : st.banks[id]?=some v) :
    (bankOp ord dst.val kind id age st).map Prod.snd=
      if v.shape.accepts (st.registers dst) && (overwrite || v.values.length<v.shape.capacity) then
        (WalkMeter.chargeState st (VM.units (st.registers dst).length) 0).map (inserted id v (st.registers dst))
      else none := by
  have count : bankCount id st=some (v.values.length,st) := by
    change ((bank id st).bind fun q => some (q.1.values.length,q.2))=_
    rw [show bank id st=some (v,st) by simp [bank,has]];rfl
  let x := st.registers dst
  let paid := WalkMeter.paid st (VM.units x.length) 0
  have paidHas : paid.banks[id]?=some v := has
  have push := pushValue id v x paid overwrite paidHas
  have normal : bankOp ord dst.val kind id age st=
      ((debit (VM.units x.length) st).bind fun q => ReleaseMachine.push id overwrite x q.2) := by
    have clear : ∀ i : Fin 64, (i.val &&& 64) = 0 := by decide
    have bit : (id &&& 64) = 0 := clear ⟨id,bounded⟩
    cases overwrite <;> simp only [Bool.false_eq_true,if_false,if_true] at op ⊢ <;>
      simp only [bankOp,bit,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,if_false,dst.isLt,guard,if_true,op,bind,StateT.bind,pure,StateT.pure,Option.bind_some,count,
        registerSource,decide_true] <;> rfl
  rw [normal,WalkMeter.chargeState]
  by_cases fuel : VM.units x.length≤st.remaining
  · have charge : debit (VM.units x.length) st=some ((),paid) := by simp [debit,fuel,paid,WalkMeter.paid]
    rw [charge,Option.bind_some,push,if_pos fuel]
    split <;> rfl
  · rw [show debit (VM.units x.length) st=none by simp [debit,fuel],Option.bind_none,Option.map_none,if_neg fuel]
    split <;> rfl

end RegScript.NanoBase.WalkBank
