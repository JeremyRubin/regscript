import RegScript.Nano.Storage.StoreRegister
import RegScript.Nano.Walk.Bank

set_option maxRecDepth 8192

namespace RegScript.NanoBase.WalkBank
open OperandFrame ReleaseMachine ControlBranch

private theorem copyPaid (src dst : Layout w m) (apart : before src dst) (fee : Body m) (f : Frame m) :
    run (fee.seq (copy src dst)) f=(run fee f).map (fun g => dst.put g (src.get g)) := by
  change (run fee f).bind (run (copy src dst))=_
  cases p : run fee f with
  | none => rfl
  | some g => exact Layout.load_all src dst apart (fun i => .pin i) g

private theorem branch (j : Fin m) (yes no : Plan m) (f : Frame m) :
    eval (.branch j yes no) f=if f j then eval yes f else eval no f := rfl
private theorem word (p : Fin w → Fin m) (k : Nat) (next : Nat → Plan m) (f : Frame m) :
    eval (.word p k next) f=if number f p≤k then eval (next (number f p)) f else none := rfl

/-- The actual bank read and pop arms test occupancy and size before
charging, then copy the selected row from the charged frame. -/
theorem movePaid (value dst : Layout Width m) (fee : Nat → Body m) (f : Frame m) (apart : before value dst) :
    eval (move value dst fee) f=
      if f (value.pin live) && (valueOf value f).length≤520 then
        (run (fee (VM.units (valueOf value f).length)) f).map (fun g => dst.put g (value.get g))
      else none := by
  rw [move,branch]
  cases occupied : f (value.pin live)
  · rfl
  · rw [if_pos rfl,word,value_length]
    simp only [Bool.true_and,decide_eq_true_eq]
    split
    · exact copyPaid value dst apart _ f
    · rfl

/-- Resolve a selected age against the represented bank. The outcome
covers an out-of-range age, a missing row and a failed copy debit. -/
theorem readPaid (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (dst : Fin 15)
    (fee : Nat → Body m) (age : Nat) (f : Frame m) (st : State) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v) :
    let b := StoreFrame.bank id cs
    let r := state.inside ((StoreFrame.store bs cs).register dst)
    eval (read state b r v.values.length age fee) f=
      if within : age<cs then
        match BankStorage.peek v.values age with
        | none => none
        | some value =>
          if value.length≤520 then
            (run (fee (VM.units value.length)) f).map (fun paid => r.put paid ((state.inside (b.slots ⟨age,within⟩)).get paid))
          else none
      else none := by
  intro b r
  have room := rep.room id v has
  by_cases hit : age<v.values.length
  · have bound : age<cs := Nat.lt_of_lt_of_le hit (Nat.le_trans room.1 room.2.2.1)
    let ix : Fin cs := ⟨age,bound⟩
    let slot := state.inside (b.slots ix)
    have marked : f (slot.pin live)=true := (rep.occupied id v has ix).trans (by simpa [ix] using hit)
    have value : valueOf slot f=v.values.reverse[age]'(by simpa using hit) := rep.value id v has ix hit
    have apart : before slot r := embedding_before state _ _ (before_symm _ _ (StoreFrame.register_slot_before dst id ix))
    rw [read,dif_pos ⟨hit,bound⟩,dif_pos bound,movePaid _ _ _ _ apart,BankStorage.peek,List.getElem?_eq_getElem (by simpa using hit)]
    change (if f (slot.pin live) && (valueOf slot f).length≤520 then _ else none)=_
    rw [marked,value];simp only [Bool.true_and,decide_eq_true_eq];rfl
  · rw [read,dif_neg (fun e => hit e.1)]
    split
    · rw [BankStorage.peek,List.getElem?_eq_none (by simp;omega)];rfl
    · rfl

end RegScript.NanoBase.WalkBank
