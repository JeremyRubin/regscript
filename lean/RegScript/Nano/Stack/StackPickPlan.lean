import RegScript.Nano.Bank.Read
import RegScript.Nano.Stack.StackDepth
import RegScript.Nano.Stack.RollRemoval

namespace RegScript.NanoBase.WalkStack
open OperandFrame CandidateProbe ControlBranch ReleaseMachine

def finishAt (state : Layout (StoreFrame.size bs cs) m) (tmp : Layout Width m) (short : 8≤bs) (fee : Nat → Body m)
    (dst n : Nat) (b : BankRegion (StoreFrame.size bs cs) cs) (age : Fin cs) (take : Bool) : Plan m :=
  let publish := WalkValue.write state tmp (by omega) dst
  let roll := fun stride => (Plan.action (fee (age.val*VM.units stride))).seq
    ((Plan.action (WalkBank.takeRows state b n age)).seq publish)
  if take then .word (fun k => state.pin (b.width k)) 520 (fun w => .branch (state.pin b.variableWidth) (roll (w+2)) (roll w))
  else publish

def chooseAt (state : Layout (StoreFrame.size bs cs) m) (tmp : Layout Width m) (short : 8≤bs) (fee : Nat → Body m)
    (take : Bool) (dst age : Nat) (b : BankRegion (StoreFrame.size bs cs) cs) (n : Nat) :=
  if good : age<n ∧ age<cs then
    let slot := state.inside (b.slots ⟨age,good.2⟩)
    (WalkBank.move slot tmp fee).seq (finishAt state tmp short fee dst n b ⟨age,good.2⟩ take)
  else WalkValue.fail

theorem indexed (state : Layout (StoreFrame.size bs cs) m) (tmp : Layout Width m) (short : 8≤bs) (fee : Nat → Body m)
    (take : Bool) (dst age : Nat) (f : Frame m) (st : State) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) :
    eval (stackAt state tmp short fee take dst age) f=st.banks[0]?.bind (fun v =>
      eval (chooseAt state tmp short fee take dst age (StoreFrame.bank ⟨0,by omega⟩ cs) v.values.length) f) := by
  have eq : stackAt state tmp short fee take dst age=
      WalkValue.withBank state ⟨0,by omega⟩ (chooseAt state tmp short fee take dst age) := by
    cases take <;>rfl
  rw [eq];exact bankChoice state ⟨0,by omega⟩ _ f st rep

theorem captureAt (state : Layout (StoreFrame.size bs cs) m) (tmp : Layout Width m) (id : Fin bs) (short : 8≤bs)
    (fee : Nat → Body m) (take : Bool) (dst : Nat) (age : Fin cs) (f : Frame m) (st : State) (v : Bank)
    (fit : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (seen : st.banks[id.val]?=some v) (inside : age.val<v.values.length)
    (free : before tmp state) :
    let b := StoreFrame.bank id cs
    let x := v.values.reverse[age.val]'(by simpa using inside)
    eval (chooseAt state tmp short fee take dst age.val b v.values.length) f=
      if x.length≤520 then (run (fee (VM.units x.length)) f).bind (fun paid =>
        eval (finishAt state tmp short fee dst v.values.length b age take)
          (tmp.put paid ((state.inside (b.slots age)).get paid))) else none := by
  intro b x
  let slot := state.inside (b.slots age)
  have occupied : f (slot.pin live)=true := (fit.occupied id v seen age).trans (by simpa using inside)
  have word : valueOf slot f=x := fit.value id v seen age inside
  have apart := before_symm tmp slot (outside_embedding state _ tmp free)
  rw [chooseAt,dif_pos ⟨inside,age.isLt⟩]
  change (eval (WalkBank.move slot tmp fee) f).bind _=_
  rw [WalkBank.movePaid slot tmp fee f apart,occupied,word]
  simp only [Bool.true_and,decide_eq_true_eq]
  split
  · rw [Option.bind_map];rfl
  · rfl

theorem rollFee (state : Layout (StoreFrame.size bs cs) m) (tmp : Layout Width m) (id : Fin bs) (short : 8≤bs)
    (fee : Nat → Body m) (dst : Nat) (age : Fin cs) (f : Frame m) (st : State) (v : Bank)
    (fit : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (seen : st.banks[id.val]?=some v) :
    let b := StoreFrame.bank id cs
    eval (finishAt state tmp short fee dst v.values.length b age true) f=
      (run (fee (age.val*VM.units v.shape.stride)) f).bind (fun g =>
        (run (WalkBank.takeRows state b v.values.length age) g).bind (eval (WalkValue.write state tmp (by omega) dst))) := by
  intro b
  have width : number f (fun k => state.pin (b.width k))=v.shape.width := fit.width id v seen
  have flag : f (state.pin b.variableWidth)=v.shape.isVariable := fit.variableWidth id v seen
  have small := (fit.room id v seen).2.2.2
  change (if number f (fun k => state.pin (b.width k))≤520 then eval _ f else none)=_
  rw [width,if_pos small]
  change (if f (state.pin b.variableWidth) then _ else _)=_
  rw [flag]
  change (bits (fun i => f (state.pin (b.width i)))).toNat=v.shape.width at width
  rw [width]
  cases present : v.shape.isVariable <;>simp [BankStorage.Shape.stride,present] <;>rfl

end RegScript.NanoBase.WalkStack
