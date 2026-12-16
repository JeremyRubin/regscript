import RegScript.NanoStackDepth
import RegScript.NanoBankPushEffect

namespace RegScript.NanoBase.WalkStack
open ReleaseMachine

/-- TOALT applies its copy debit and appends to the alternate stack. -/
def deposit (st : State) (x : Bytes) := (st.banks[1]?).bind (fun v =>
  if v.shape.accepts x && v.values.length<v.shape.capacity then
    (WalkMeter.chargeState st (VM.units x.length) 0).map (WalkBank.inserted 1 v x)
  else none)

private theorem depositStep (st : State) (x : Bytes) (clear : st.code=[]) :
    FramedPolicy.finish ((debit (VM.units x.length) st).bind (fun paid => ReleaseMachine.push 1 false x paid.2))=deposit st x := by
  unfold deposit
  cases seen : st.banks[1]? with
  | none =>
    by_cases fuel : VM.units x.length≤st.remaining
    · let t := WalkMeter.paid st (VM.units x.length) 0
      have spent : debit (VM.units x.length) st=some ((),t) := by rw [debit,if_pos fuel];rfl
      have gone : bank 1 t=none := by simp [bank,show t.banks[1]?=none from seen]
      rw [spent,Option.bind_some]
      simp only [ReleaseMachine.push,bind,StateT.bind,gone,Option.bind_none];rfl
    · rw [debit,if_neg fuel];rfl
  | some v =>
    simp only [Option.bind_some]
    by_cases fuel : VM.units x.length≤st.remaining
    · let t := WalkMeter.paid st (VM.units x.length) 0
      have spent : debit (VM.units x.length) st=some ((),t) := by rw [debit,if_pos fuel];rfl
      rw [spent,Option.bind_some,WalkBank.pushValue 1 v x t false (show t.banks[1]?=some v from seen)]
      simp only [Bool.false_or]
      split
      · rw [WalkMeter.chargeState,if_pos fuel]
        have done_ : (WalkBank.inserted 1 v x t).code=[] := clear
        change FramedPolicy.finish (some ((),WalkBank.inserted 1 v x t))=some (WalkBank.inserted 1 v x t)
        simp [FramedPolicy.finish,done_,guard]
      · rfl
    · rw [debit,if_neg fuel,WalkMeter.chargeState,if_neg fuel];split <;>rfl

theorem depositSource (host : ReleaseMachine.Host) (os : List Nat) (offset : Nat) (h tag : UInt8) (st : State)
    (hdr : h.toNat/16=11) (clear : ∀ x t,ReleaseMachine.source os.head? tag {st with code:=[]}=some (x,t) → t.code=[]) :
    ReleaseMachine.ordinary host os offset h [25,tag] st=
      (ReleaseMachine.source os.head? tag {st with code:=[]}).bind (fun p => deposit p.2 p.1) := by
  rw [FramedPolicy.ordinary host os offset h 25 [tag] st hdr (by decide)]
  change FramedPolicy.finish ((((codeByte {st with code:=[tag]}).bind (fun q => ReleaseMachine.source os.head? q.1 q.2)).bind fun p =>
    ((debit (VM.units p.1.length) p.2).bind fun r => ReleaseMachine.push 1 false p.1 r.2)))=_
  simp only [codeByte,pure,Option.bind_some]
  cases fetch : ReleaseMachine.source os.head? tag {st with code:=[]} with
  | none => rfl
  | some p =>
    obtain ⟨x,t⟩ := p
    simp only [Option.bind_some]
    exact depositStep t x (clear x t fetch)

end RegScript.NanoBase.WalkStack
