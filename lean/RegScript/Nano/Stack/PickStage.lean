import RegScript.Nano.Stack.RollStage

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe ControlBranch PresentedExecution ReleaseMachine

private abbrev cs := RawSpend.cells
set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

theorem stackAtAge (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (dst age : Nat) (take : Bool)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) (safe : BorrowedSafe i) :
    let state := MountedSeed.store s extra
    let tmp := rowTemp s 64 cs (workspace extra)
    let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
    Option.Rel (holds i refs os) (eval (WalkStack.stackAt state tmp (by decide) fee take dst age) f)
      ((WalkStack.picked st age take).bind (fun v => (ReleaseMachine.write dst v.1 v.2).map Prod.snd)) := by
  intro state tmp fee
  rw [WalkStack.indexed state tmp (by decide) fee take dst age f st old.1.values,WalkStack.selected]
  cases seen : st.banks[0]? with
  | none => exact .none
  | some v =>
    simp only [Option.bind_some]
    let id : Fin 64 := ⟨0,by decide⟩
    let b := StoreFrame.bank id cs
    have room := old.1.values.room id v seen
    have bound : v.values.length≤cs := Nat.le_trans room.1 room.2.2.1
    by_cases inside : age<v.values.length
    · let ix : Fin cs := ⟨age,Nat.lt_of_lt_of_le inside bound⟩
      let x := v.values.reverse[age]'(by simpa using inside)
      have read : BankStorage.peek v.values age=some x := List.getElem?_eq_getElem _
      have mem : x∈v.values := List.mem_reverse.mp (List.getElem_mem _)
      have size := rowBounds 64 cs 0 st old.1.fits v seen x mem
      change Option.Rel _ (eval (WalkStack.chooseAt state tmp (by decide) fee take dst ix.val b v.values.length) f) _
      rw [WalkStack.captureAt state tmp id (by decide) fee take dst ix f st v old.1.values seen inside (rowTemp_store s 64 cs (workspace extra)),
        if_pos size,read,Option.bind_some]
      have ch := charge i safe refs os f st old (VM.units x.length) 0 (by unfold VM.units;omega)
      rw [←costBody] at ch
      apply thenStep ch
      intro paid t _ receipt kept
      have model : t=WalkMeter.paid st (VM.units x.length) 0 := by unfold WalkMeter.chargeState at receipt;split at receipt <;>simp_all
      subst t
      let t := WalkMeter.paid st (VM.units x.length) 0
      let row := (state.inside (b.slots ix)).get paid
      let g := tmp.put paid row
      have has : t.banks[0]?=some v := seen
      have value : BankProgram.decodeRow 520 row=x := copiedValue state id ix paid t v x kept.1.1.values has read
      have word : valueOf tmp g=x := by change BankProgram.decodeRow 520 (tmp.get (tmp.put paid row))=x;rw [Layout.get_put];exact value
      exact finishPick i refs os g t (tempValue i refs os paid t kept.1 row borrow) v has dst ix inside take x word size borrow safe
    · have missing : BankStorage.peek v.values age=none := List.getElem?_eq_none (by simp;omega)
      rw [WalkStack.chooseAt,dif_neg (fun h => inside h.1),missing];exact .none

theorem stackTooFar (st : ReleaseMachine.State) (age dst : Nat) (take : Bool) (fit : StoreFrame.fits 64 cs st) (outside : cs≤age) :
    ((WalkStack.picked st age take).bind (fun v => (ReleaseMachine.write dst v.1 v.2).map Prod.snd))=none := by
  rw [WalkStack.selected]
  cases seen : st.banks[0]? with
  | none => rfl
  | some v =>
    obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp seen
    simp only [StoreFrame.fits,Bool.and_eq_true,List.all_eq_true] at fit
    have room := fit.2 v (eq ▸ List.getElem_mem ix)
    simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq] at room
    have limit : v.values.length≤cs := Nat.le_trans room.1.1 room.1.2.2.1
    have empty : BankStorage.peek v.values age=none := List.getElem?_eq_none (by simp;omega)
    rw [Option.bind_some,empty];rfl

end RegScript.NanoBase.MountedTrace
