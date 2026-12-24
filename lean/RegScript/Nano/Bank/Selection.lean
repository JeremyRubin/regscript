import RegScript.Nano.Stack.PushedStore
import RegScript.Nano.Walk.Bank

namespace RegScript.NanoBase.WalkBank
open ReleaseMachine OperandFrame ControlBranch

theorem use_installed (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (reg : Layout Width m) (op pc w : Nat) (short : Bool) (id : Fin bs) (f : Frame m) (st : State) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v) :
    eval (use state bytes fee reg op pc w short id.val) f=
      eval (operation state bytes fee (StoreFrame.bank id cs) reg op pc w v.values.length short) f := by
  have present := rep.installed id
  rw [has] at present
  have count : number f (state.inside (StoreFrame.bank id cs).count).pin=v.values.length := rep.count id v has
  have room := rep.room id v has
  have bound : v.values.length≤cs := Nat.le_trans room.1 room.2.2.1
  rw [use,dif_pos id.isLt]
  change (if f (state.pin (StoreFrame.bank id cs).present) then eval _ f else _) = _
  rw [if_pos (show f (state.pin (StoreFrame.bank id cs).present)=true from present)]
  change (if number f (state.inside (StoreFrame.bank id cs).count).pin≤cs then eval _ f else none)=_
  rw [count,if_pos bound]
  exact congrArg (fun n => eval (operation state bytes fee (StoreFrame.bank id cs) reg op pc w n short) f) count

theorem use_missing (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (reg : Layout Width m) (op pc w : Nat) (short : Bool) (id : Nat) (f : Frame m) (st : State)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (absent : st.banks[id]?=none) :
    eval (use state bytes fee reg op pc w short id) f=none := by
  by_cases ok : id<bs
  · have present := rep.installed ⟨id,ok⟩
    rw [absent] at present
    change f (state.pin (StoreFrame.bank ⟨id,ok⟩ cs).present)=false at present
    rw [use,dif_pos ok]
    change (if f (state.pin (StoreFrame.bank ⟨id,ok⟩ cs).present) then _ else _) = _
    rw [if_neg (by rw [present]; decide)]
    rfl
  · rw [use,dif_neg ok];rfl

/-- COUNT publishes the release VM's eight-byte count word and preserves
the bank and the rest of the caller frame. -/
theorem count (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (dst : Fin 15) (id : Fin bs) (pc w : Nat) (short : Bool) (f : Frame m) (st : State) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v)
    (kind : Nat) (ord : Option Nat) (age : Option ReleaseControl.BankAge) (op : (if kind<160 then (kind-64)/16 else kind-160)=5) :
    let r := state.inside ((StoreFrame.store bs cs).register dst)
    let t := {st with registers := fun i => if i.val=dst.val then ReleaseWords.word v.values.length.toUInt32.toNat else st.registers i}
    ∃ g,eval (use state bytes fee r 5 pc w short id.val) f=some g ∧
      ReleaseMachine.bankOp ord dst.val kind id.val age st=some ((),t) ∧
      StoreHolds (StoreFrame.store bs cs) (state.get g) t ∧
      ∀ j,r.localPin j=none → g j=f j := by
  intro r t
  let val := ReleaseWords.word v.values.length.toUInt32.toNat
  let row := BankProgram.encodeValue 520 val
  let g := r.put f row
  have fits : val.length≤520 := by simp [val,ReleaseWords.word,VM.bigEndian]
  have banked : bankCount id.val st=some (v.values.length,st) := by
    change ((bank id.val st).bind fun q => some (q.1.values.length,q.2))=_
    rw [show bank id.val st=some (v,st) by simp [bank,has]];rfl
  have saved : ReleaseMachine.write dst.val val st=some ((),t) := by
    have small := dst.isLt
    simp [ReleaseMachine.write,show dst.val≠15 by omega,small,fits,guard];rfl
  refine ⟨g,?_,?_,?_,?_⟩
  · rw [use_installed state bytes fee r 5 pc w short id f st v rep has]
    change run (r.link (Product.constant row)) f=some g
    rw [Layout.link_eq,Product.constant_eq];rfl
  · have ordinary : (kind == 0xa2) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      subst kind
      contradiction
    simp only [bankOp,ordinary,Bool.false_and,Bool.false_eq_true,if_false,dst.isLt,guard,if_true,op,pure_bind]
    change ((bankCount id.val st).bind fun q => ReleaseMachine.write dst.val (ReleaseWords.word q.1.toUInt32.toNat) q.2)=_
    rw [banked];exact saved
  · have keep := StoreFrame.after_register bs cs (state.get f) st rep dst row
    rw [show BankProgram.decodeRow 520 row=val from BankProgram.decode_encode _ _ fits fits] at keep
    simpa only [g,r,Layout.inside_put,Layout.get_put] using keep
  · intro j off;rw [show g=r.put f row from rfl,Layout.put,off]

end RegScript.NanoBase.WalkBank
