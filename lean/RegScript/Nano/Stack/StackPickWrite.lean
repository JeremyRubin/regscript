import RegScript.Nano.Stack.StackPickSource
import RegScript.Nano.Bank.PushEffect

namespace RegScript.NanoBase.WalkStack
open ReleaseMachine OperandFrame

def resultAt (st : State) (v : Bank) (take : Bool) (age dst : Nat) (x : Bytes) :=
  if take then (WalkMeter.chargeState st (age*VM.units v.shape.stride) 0).bind (fun t =>
    (ReleaseMachine.write dst x (erased v age t)).map Prod.snd)
  else (ReleaseMachine.write dst x st).map Prod.snd

theorem selected (st : State) (take : Bool) (age dst : Nat) :
    (picked st age take).bind (fun v => (ReleaseMachine.write dst v.1 v.2).map Prod.snd)=
      (st.banks[0]?).bind (fun v => (BankStorage.peek v.values age).bind (fun x =>
        (WalkMeter.chargeState st (VM.units x.length) 0).bind (fun t => resultAt t v take age dst x))) := by
  simp only [picked,bind,Option.bind_assoc]
  cases take <;>simp [resultAt,Option.bind_assoc]

theorem fitErased (bs cs age : Nat) (st : State) (v : Bank) (seen : st.banks[0]?=some v) (fit : StoreFrame.fits bs cs st) :
    StoreFrame.fits bs cs (erased v age st) := by
  simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at fit ⊢
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp seen
  have valid := fit.2 v (eq ▸ List.getElem_mem ix)
  simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  refine ⟨⟨by simpa [erased] using fit.1.1,fit.1.2⟩,?_⟩
  intro b has
  rcases List.mem_or_eq_of_mem_set has with old|rfl
  · exact fit.2 b old
  · change StoreFrame.validBank cs {v with values:=v.values.eraseIdx (v.values.length-1-age)}=true
    simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨⟨Nat.le_trans (List.length_eraseIdx_le ..) valid.1.1,valid.1.2⟩,fun w present => valid.2 w (List.mem_of_mem_eraseIdx present)⟩

end RegScript.NanoBase.WalkStack
