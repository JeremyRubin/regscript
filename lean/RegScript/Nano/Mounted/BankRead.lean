import RegScript.Nano.Mounted.BankPush
import RegScript.Nano.Bank.PeekPlan
import RegScript.Nano.Bank.PeekSource

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeRefinement TapeWalk ControlBranch ReleaseMachine

private abbrev cs := RawSpend.cells

theorem publishRead {bs cs m : Nat} (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (dst : Fin 15) (age : Fin cs)
    (f : Frame m) (st : ReleaseMachine.State) (v : Bank) (x : Bytes)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (bank : st.banks[id.val]?=some v)
    (seen : BankStorage.peek v.values age.val=some x) :
    let b := StoreFrame.bank id cs
    let r := state.inside ((StoreFrame.store bs cs).register dst)
    let g := r.put f ((state.inside (b.slots age)).get f)
    StoreHolds (StoreFrame.store bs cs) (state.get g) (WalkBank.recorded dst x st) ∧
      ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id j → g j=f j := by
  intro b r g
  obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp seen
  have value := (rep.value id v bank age (by simpa using inside)).trans eq
  let row := (state.inside (b.slots age)).get f
  have word : BankProgram.decodeRow 520 row=x := value
  have recorded := StoreFrame.after_register bs cs (state.get f) st rep dst row
  rw [word] at recorded
  refine ⟨?_,?_⟩
  · simpa only [g,r,row,WalkBank.recorded,Layout.inside_put,Layout.get_put] using recorded
  · intro j off;change r.put f _ j=f j; rw [Layout.put,show r.localPin j=none from off.1 dst]

private theorem chosenRead (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (id : Fin 64) (dst : Fin 15) (v : Bank) (n : Nat) (has : st.banks[id.val]?=some v) (old : holds i refs os f st)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra)) (safe : BorrowedSafe i) :
    let state := MountedSeed.store s extra
    let b := StoreFrame.bank id cs
    let r := state.inside ((StoreFrame.store 64 cs).register dst)
    let fee := fun fuel => PresentedWalk.cost s 64 cs (workspace extra) fuel 0
    Option.Rel (holds i refs os) (eval (WalkBank.read state b r v.values.length n fee) f)
      ((BankStorage.peek v.values n).bind fun x => if x.length≤520 then
        (WalkMeter.chargeState st (VM.units x.length) 0).map (WalkBank.recorded dst x) else none) := by
  intro state b r fee
  rw [WalkBank.readPaid state id dst fee n f st v old.1.values has]
  by_cases good : n<cs
  · rw [dif_pos good]
    cases val : BankStorage.peek v.values n with
    | none => exact .none
    | some x =>
      simp only [Option.bind_some]
      by_cases size : x.length≤520
      · rw [if_pos size,if_pos size]
        have charge_ := charge i safe refs os f st old (VM.units x.length) 0 (by unfold VM.units;omega)
        rw [←costBody] at charge_
        rw [Option.map_eq_bind]
        apply thenMap charge_
        intro paid t receipt kept
        have model : t=WalkMeter.paid st (VM.units x.length) 0 := by
          unfold WalkMeter.chargeState at receipt;split at receipt <;> simp_all
        subst t
        let t := WalkMeter.paid st (VM.units x.length) 0
        have original : t.banks[id.val]?=some v := has
        obtain ⟨rep,outside⟩ := publishRead state id dst ⟨n,good⟩ paid t v x kept.1.1.values original val
        have wrote := WalkBank.saveRegister dst x t
        rw [if_pos size] at wrote
        have fits := StoreFrame.after_write_fits 64 cs dst.val t _ x kept.1.1.fits wrote
        exact .some (bankChange i refs os paid _ t _ _ id kept.1 borrow rep fits outside)
      · rw [if_neg size,if_neg size];exact .none
  · have room := old.1.values.room id v has
    have limit : v.values.length≤cs := Nat.le_trans room.1 room.2.2.1
    have empty : BankStorage.peek v.values n=none := List.getElem?_eq_none (by simp;omega)
    rw [dif_neg good,empty];exact .none

/-- READ from any scanned named bank and every admitted age encoding. -/
theorem bankReadAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (start : holds i refs os f st)
    (pc len w ifs dst kind id : Nat) (age : Option (UInt8 × Nat))
    (positioned : Positioned (ports s extra) origin pc len os f) (tok : reader i pc len refs.length=.atom w (.bank dst kind id age))
    (code : WalkBank.family kind=0)
    (normal : WalkBank.front kind id = false)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra)) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      ((ReleaseMachine.bankOp os.head? dst kind id age st).map Prod.snd) := by
  let state := MountedSeed.store s extra
  let bytes := (ports s extra).bytes
  let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
  obtain ⟨valid,wire,rest,field,pin,width,route⟩ := namedBank i ops defs call refs os f st start pc len w ifs dst kind id age tok
  rw [route,if_neg (by simp [normal]),code]
  let r : Fin 15 := ⟨dst,valid⟩
  let reg := state.inside ((StoreFrame.store 64 cs).register r)
  cases has : st.banks[id]? with
  | none =>
    rw [WalkBank.use_missing state bytes fee reg _ pc w _ id f st start.1.values has,
      missingBank st dst kind id os.head? age valid (by simpa [normal] using has)]
    exact .none
  | some v =>
    let bid : Fin 64 := ⟨id,Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp has).1 (bankCountBound _ _ st start.1.fits)⟩
    obtain ⟨h,k,_,_,_,_,_,raw,lo,hi,_,_⟩ := TapeBytes.bankPrefix _ _ _ _ _ _ _ _ _ _ tok
    have mode : kind/16=4 ∨ kind=160 ∨ kind=166 := by unfold WalkBank.family at code;split at code <;>omega
    have bounds (ord : Nat) (ok : os.head?=some ord) : ord<256 := by
      cases start.2.1 with
      | nil => contradiction
      | cons _ _ fit _ _ => cases ok;exact fit
    rw [WalkBank.peekPlan state bytes fee bid r pc w kind wire rest age os.head? f st v start.1.values has mode field width pin bounds positioned.ordinal,
      WalkBank.peek_source id v r st kind os.head? age code has]
    cases v_ : age.bind (fun item => WalkBank.selectedAge st.registers os.head? item.1 item.2) with
    | none => exact .none
    | some n => exact chosenRead i refs os f st bid r v n has start borrow safe

end RegScript.NanoBase.MountedTrace
