import RegScript.Nano.Mounted.BankRead
import RegScript.Nano.Bank.PopPlan

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeRefinement TapeWalk ControlBranch ReleaseMachine

private abbrev cs := RawSpend.cells

/-- A POP in either direction copies the selected bank row to the
destination, retires the correct row, and charges the selected value. -/
theorem popAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (start : holds i refs os f st)
    (pc len w ifs dst kind id : Nat) (age : Option ReleaseControl.BankAge) (oldest : Bool)
    (tok : reader i pc len refs.length=.atom w (.bank dst kind id age))
    (code : WalkBank.family kind=if oldest then 4 else 3)
    (normal : WalkBank.front kind id = false)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra)) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      ((ReleaseMachine.bankOp os.head? dst kind id age st).map Prod.snd) := by
  let state := MountedSeed.store s extra
  let bytes := (ports s extra).bytes
  let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
  obtain ⟨valid,_,_,_,_,_,route⟩ := namedBank i ops defs call refs os f st start pc len w ifs dst kind id age tok
  rw [route,if_neg (by simp [normal]),code]
  let r : Fin 15 := ⟨dst,valid⟩
  let reg := state.inside ((StoreFrame.store 64 cs).register r)
  cases seen : st.banks[id]? with
  | none =>
    rw [WalkBank.use_missing state bytes fee reg _ pc w _ id f st start.1.values seen,
      missingBank st dst kind id os.head? age valid (by simpa [normal] using seen)]
    exact .none
  | some v =>
    let bid : Fin 64 := ⟨id,Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp seen).1 (bankCountBound _ _ st start.1.fits)⟩
    rw [WalkBank.pop_source id v r st kind os.head? age code seen]
    by_cases empty : v.values=[]
    · rw [WalkBank.popEmpty state bytes fee bid reg pc w _ oldest f st v start.1.values seen empty]
      simp only [BankStorage.peek,empty,List.reverse_nil,List.getElem?_nil,Option.bind_none]
      exact .none
    · have pos := List.length_pos_iff.mpr empty
      have room := start.1.values.room bid v seen
      have bound : v.values.length≤cs := Nat.le_trans room.1 room.2.2.1
      have ixBound : WalkBank.endAge v oldest<v.values.length := by cases oldest <;> simp [WalkBank.endAge] <;>omega
      let ix : Fin cs := ⟨WalkBank.endAge v oldest, Nat.lt_of_lt_of_le ixBound bound⟩
      let x := v.values.reverse[ix.val]'(by simpa [ix] using ixBound)
      have val : BankStorage.peek v.values ix.val=some x := List.getElem?_eq_getElem _
      rw [WalkBank.popPresent state bytes fee bid r pc w _ oldest f st v start.1.values seen pos,val,Option.bind_some]
      by_cases size : x.length≤520
      · rw [if_pos size,if_pos size]
        have charge_ := charge i safe refs os f st start (VM.units x.length) 0 (by unfold VM.units;omega)
        rw [←costBody] at charge_
        apply thenMap charge_
        intro paid t receipt kept
        have model : t=WalkMeter.paid st (VM.units x.length) 0 := by
          unfold WalkMeter.chargeState at receipt;split at receipt <;> simp_all
        subst t
        let t := WalkMeter.paid st (VM.units x.length) 0
        let regState := WalkBank.recorded r x t
        have original : t.banks[id]?=some v := seen
        obtain ⟨rep,keepReg⟩ := publishRead state bid r ix paid t v x kept.1.1.values original val
        let b := StoreFrame.bank bid cs
        let copied := reg.put paid ((state.inside (b.slots ix)).get paid)
        have short : v.values.length-1<2^64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le ..) bound) (show cs<2^64 by decide)
        obtain ⟨g,ran,deleted,keepBank⟩ := WalkBank.endRows_eq state bid v.values.length ⟨pos,bound⟩ oldest copied short
        rw [ran]
        have has : regState.banks[id]?=some v := seen
        have final := StoreFrame.after_pop state bid oldest copied g regState v rep has pos deleted
        have saved := WalkBank.saveRegister r x t
        rw [if_pos size] at saved
        have fit := StoreFrame.after_write_fits 64 cs r.val t _ x kept.1.1.fits saved
        have bounded := WalkBank.fitRemoved 64 cs id regState v has fit oldest
        exact .some (bankChange i refs os paid g t _ _ bid kept.1 borrow final bounded
          (fun j off => (keepBank j off).trans (keepReg j off)))
      · rw [if_neg size,if_neg size];exact .none

end RegScript.NanoBase.MountedTrace
