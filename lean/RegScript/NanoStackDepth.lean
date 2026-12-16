import RegScript.NanoMountedRow
import RegScript.NanoStackWidth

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

theorem depthSource (host : ReleaseMachine.Host) (os : List Nat) (offset : Nat) (h : UInt8) (st : State) (header : h.toNat/16=11) :
    ReleaseMachine.ordinary host os offset h [22] st=
      (st.banks[0]?).bind (fun v => (ReleaseMachine.write (h.toNat%16) (ReleaseWords.word v.values.length) {st with code:=[]}).map Prod.snd) := by
  let t := {st with code:=[]}
  rw [FramedPolicy.ordinary host os offset h 22 [] st header (by decide)]
  change FramedPolicy.finish (((bankCount 0 t).bind (fun p => ReleaseMachine.write (h.toNat%16) (ReleaseWords.word p.1) p.2)))=_
  have count : bankCount 0 t=(st.banks[0]?).map (fun v => (v.values.length,t)) := by
    change ((bank 0 t).bind (fun q => some (q.1.values.length,q.2)))=_
    simp only [bank,t]
    cases st.banks[0]? <;>rfl
  rw [count]
  cases b : st.banks[0]? with
  | none => rfl
  | some v =>
    simp only [Option.bind_some,Option.map_some]
    cases saved : ReleaseMachine.write (h.toNat%16) (ReleaseWords.word v.values.length) t with
    | none => rfl
    | some p =>
      obtain ⟨u,next⟩ := p
      cases u
      have clear : next.code=[] := congrArg ReleaseMachine.State.code (MountedTrace.writeFields _ _ _ _ saved)
      simp [FramedPolicy.finish,clear,guard]

end RegScript.NanoBase.WalkStack
