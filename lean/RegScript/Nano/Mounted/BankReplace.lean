import RegScript.Nano.Mounted.BankRead
import RegScript.Nano.Bank.Replace

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeRefinement TapeWalk ControlBranch ReleaseMachine

private abbrev cs := RawSpend.cells

/-- BWRITE updates exactly its live age and pays for the register value. -/
theorem bankReplaceAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (start : holds i refs os f st)
    (pc len w ifs dst kind id : Nat) (age : Option ReleaseControl.BankAge)
    (positioned : Positioned (ports s extra) origin pc len os f) (tok : reader i pc len refs.length=.atom w (.bank dst kind id age))
    (code : WalkBank.family kind=6)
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
    let b := StoreFrame.bank bid cs
    have done_ (n : Nat) (bad : cs-1<n) : eval (WalkBank.replaceAt state b reg v.values.length n fee) f=none := by
      change RawSpend.cells-1<n at bad
      rw [WalkBank.replaceAt,dif_neg (fun h => (by omega : ¬n<RawSpend.cells) h.2)];rfl
    rw [WalkBank.use_installed state bytes fee reg 6 pc w _ bid f st v start.1.values has]
    rw [show WalkBank.operation state bytes fee b reg 6 pc w v.values.length (kind<160) =
        WalkBank.indexed state bytes pc w (kind<160) (fun n => WalkBank.replaceAt state b reg v.values.length n fee) by rfl,
      WalkBank.indexedPlan state bytes pc w kind wire rest age _ os.head? f st start.1.values start.1.ages mode field width pin bounds positioned.ordinal done_,
      WalkBank.replace_source id v r st kind os.head? age code has]
    cases selected : WalkBank.resolution st os.head? age with
    | none => exact .none
    | some pair =>
      obtain ⟨n,t⟩ := pair
      obtain ⟨moved,kept⟩ := ageChange i refs os f st t age n start borrow selected
      let f := WalkBank.afterAge state age n f
      let st := t
      let x := st.registers r
      have has : st.banks[id]?=some v := by rw [show st.banks=_ from kept];exact has
      have start : holds i refs os f st := moved
      simp only [Option.bind_some]
      by_cases hit : n<v.values.length
      · have bound : n<cs := Nat.lt_of_lt_of_le hit (Nat.le_trans (start.1.values.room bid v has).1 (start.1.values.room bid v has).2.2.1)
        let a : Fin cs := ⟨n,bound⟩
        rw [WalkBank.replacePaid state bid r a fee f st v start.1.values has hit]
        simp only [hit,true_and]
        by_cases fits : v.shape.accepts x=true
        · rw [if_pos fits,if_pos fits]
          have fit := start.1.fits
          simp only [StoreFrame.fits,Bool.and_eq_true,List.all_eq_true] at fit
          have size : x.length≤520 := of_decide_eq_true (fit.1.2 r (List.mem_finRange r))
          have paid := charge i safe refs os f st start (VM.units x.length) 0 (by unfold VM.units;omega)
          rw [←costBody] at paid
          rw [Option.map_eq_bind]
          apply thenMap paid
          intro g t charged ok
          have model : t=WalkMeter.paid st (VM.units x.length) 0 := by
            unfold WalkMeter.chargeState at charged;split at charged <;> simp_all
          subst t
          let t := WalkMeter.paid st (VM.units x.length) 0
          have installed : t.banks[id]?=some v := has
          obtain ⟨rep,keep⟩ := WalkBank.replaceStore state bid r a g t v ok.1.1.values installed hit
          exact .some (bankChange i refs os g _ t _ _ bid ok.1 borrow rep
            (WalkBank.fitReplaced 64 cs id n t v installed ok.1.1.fits x size) keep)
        · rw [if_neg fits,if_neg fits];exact .none
      · rw [WalkBank.replaceAt,dif_neg (fun h => hit h.1),if_neg (fun h => hit h.1)];exact .none

end RegScript.NanoBase.MountedTrace
