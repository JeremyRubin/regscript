import RegScript.Nano.Mounted.Row
import RegScript.Nano.Stack.StackWidth

set_option maxRecDepth 8192

namespace RegScript.NanoBase.WalkStack
open OperandFrame ControlBranch CandidateProbe ReleaseMachine

theorem bankChoice (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (next : BankRegion (StoreFrame.size bs cs) cs → Nat → Plan m)
    (f : Frame m) (st : State) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) :
    eval (WalkValue.withBank state id next) f=(st.banks[id.val]?).bind (fun v => eval (next (StoreFrame.bank id cs) v.values.length) f) := by
  have present := rep.installed id
  change (if f (state.pin (StoreFrame.bank id cs).present) then _ else _) = _
  cases seen : st.banks[id.val]? with
  | none =>
    simp only [seen,Option.isSome_none] at present
    rw [if_neg (by rw [show f (state.pin (StoreFrame.bank id cs).present)=false from present];decide)];rfl
  | some v =>
    rw [seen] at present
    rw [if_pos (show f (state.pin (StoreFrame.bank id cs).present)=true from present)]
    have count : number f (state.inside (StoreFrame.bank id cs).count).pin=v.values.length := rep.count id v seen
    have space := rep.room id v seen
    change (if number f (state.inside (StoreFrame.bank id cs).count).pin≤cs then eval (next _ (number f (state.inside (StoreFrame.bank id cs).count).pin)) f else none)=_
    rw [count,if_pos (Nat.le_trans space.1 space.2.2.1)];rfl

private theorem initialized (l : Layout n m) (v : Frame n) (next : Plan m) (f : Frame m) :
    eval ((Plan.action (l.link (Product.constant v))).seq next) f=eval next (l.put f v) := by
  change (run (l.link (Product.constant v)) f).bind _=_
  rw [Layout.link_eq,Product.constant_eq];rfl

theorem depthPlan (state : Layout (StoreFrame.size bs cs) m) (tmp : Layout Width m) (short : 8≤bs) (bytes : UlebSelect.BytePins m)
    (fee : Nat → Body m) (dst pc : Nat) (f : Frame m) (st : State) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) :
    eval (plan state tmp short bytes fee dst 22 pc 2) f=
      (st.banks[0]?).bind (fun v => eval (WalkValue.write state tmp (by omega) dst)
        (tmp.put f (BankProgram.encodeValue 520 (ReleaseWords.word v.values.length)))) := by
  simp only [plan,if_true]
  rw [bankChoice state ⟨0,by omega⟩ _ f st rep]
  apply congrArg (Option.bind st.banks[0]?)
  funext v
  exact initialized tmp _ _ f

end RegScript.NanoBase.WalkStack
