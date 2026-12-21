import RegScript.Nano.Bank.PopSource
import RegScript.Nano.Storage.EndRemoval
import RegScript.Nano.Bank.Read
import RegScript.Nano.Bank.Selection

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch ReleaseMachine

private theorem after (p : Plan m) (b : Body m) (f : Frame m) : eval (p.seq (.action b)) f=(eval p f).bind (run b) := rfl

private theorem selectPop (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat→Body m)
    (b : BankRegion (StoreFrame.size bs cs) cs) (r : Layout Width m) (pc w count : Nat) (short oldest : Bool) :
    operation state bytes fee b r (if oldest then 4 else 3) pc w count short=pop state b r count oldest fee := by
  cases oldest <;> rfl

theorem popEmpty (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat→Body m)
    (id : Fin bs) (r : Layout Width m) (pc w : Nat) (short oldest : Bool) (f : Frame m) (st : State) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v) (nil : v.values=[]) :
    eval (use state bytes fee r (if oldest then 4 else 3) pc w short id.val) f=none := by
  rw [use_installed state bytes fee r _ pc w short id f st v rep has,selectPop,nil,pop,dif_neg (by simp)];rfl

theorem popTo (state : Layout (StoreFrame.size bs cs) m) (fee : Nat→Body m)
    (id : Fin bs) (r : Layout Width m) (oldest : Bool) (f : Frame m) (st : State) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v) (pos : 0<v.values.length)
    (separate : ∀ j,before (state.inside ((StoreFrame.bank id cs).slots j)) r) :
    let b := StoreFrame.bank id cs
    let ok := And.intro pos (Nat.le_trans (rep.room id v has).1 (rep.room id v has).2.2.1)
    let ix : Fin cs := ⟨endAge v oldest,by cases oldest <;> simp [endAge] <;>omega⟩
    let x := v.values.reverse[ix.val]'(by cases oldest <;> simp [ix,endAge] <;>omega)
    eval (pop state b r v.values.length oldest fee) f=
      if x.length≤520 then
        (run (fee (VM.units x.length)) f).bind (fun paid => run (endRows state b v.values.length ok oldest)
          (r.put paid ((state.inside (b.slots ix)).get paid)))
      else none := by
  intro b ok ix x
  let slot := state.inside (b.slots ix)
  have hit : ix.val<v.values.length := by cases oldest <;>simp [ix,endAge] <;>omega
  have live_ : f (slot.pin live)=true := (rep.occupied id v has ix).trans (by simpa using hit)
  have value : valueOf slot f=x := rep.value id v has ix hit
  have apart : before slot r := separate ix
  rw [pop,dif_pos ok]
  have source : (if oldest then state.inside (b.slots ⟨v.values.length-1,by omega⟩) else state.inside (b.slots ⟨0,by omega⟩))=slot := by cases oldest <;>rfl
  change eval ((move (if oldest then state.inside (b.slots ⟨v.values.length-1,by omega⟩) else state.inside (b.slots ⟨0,by omega⟩)) r fee).seq (.action (endRows state b v.values.length ok oldest))) f=_
  rw [source,after,movePaid slot r fee f apart,live_,value]
  simp only [Bool.true_and,decide_eq_true_eq]
  split
  · rw [Option.bind_map];rfl
  · rfl

theorem popPresent (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat→Body m)
    (id : Fin bs) (dst : Fin 15) (pc w : Nat) (short oldest : Bool) (f : Frame m) (st : State) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v) (pos : 0<v.values.length) :
    let r := state.inside ((StoreFrame.store bs cs).register dst)
    let b := StoreFrame.bank id cs
    let ok := And.intro pos (Nat.le_trans (rep.room id v has).1 (rep.room id v has).2.2.1)
    let ix : Fin cs := ⟨endAge v oldest,by cases oldest <;> simp [endAge] <;>omega⟩
    let x := v.values.reverse[ix.val]'(by cases oldest <;> simp [ix,endAge] <;>omega)
    eval (use state bytes fee r (if oldest then 4 else 3) pc w short id.val) f=
      if x.length≤520 then
        (run (fee (VM.units x.length)) f).bind (fun paid => run (endRows state b v.values.length ok oldest)
          (r.put paid ((state.inside (b.slots ix)).get paid)))
      else none := by
  intro r b ok ix x
  rw [use_installed state bytes fee r _ pc w short id f st v rep has,selectPop]
  exact popTo state fee id r oldest f st v rep has pos
    (fun ix => embedding_before state _ _ (before_symm _ _ (StoreFrame.register_slot_before dst id ix)))

end RegScript.NanoBase.WalkBank
