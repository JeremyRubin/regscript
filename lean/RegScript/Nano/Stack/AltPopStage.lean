import RegScript.Nano.Stack.StackStages
import RegScript.Nano.Mounted.Depth
import RegScript.Nano.Stack.AltPopSource
import RegScript.Nano.Bank.PopPlan
import RegScript.Nano.Mounted.Meter

set_option maxRecDepth 8192
set_option maxHeartbeats 550000
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe TapeRefinement TapeWalk ControlBranch PresentedExecution ReleaseMachine

private abbrev cs := RawSpend.cells

private theorem cellLimit : cs<2^64 := by decide
set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

theorem pulled (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (dst : Nat) (v : Bank) (has : st.banks[1]?=some v)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) (safe : BorrowedSafe i) :
    let state := MountedSeed.store s extra
    let tmp := rowTemp s 64 cs (workspace extra)
    let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
    let b := StoreFrame.bank (1 : Fin 64) cs
    Option.Rel (holds i refs os) (eval ((WalkBank.pop state b tmp v.values.length false fee).seq (WalkValue.write state tmp (by decide) dst)) f)
      ((BankStorage.peek v.values 0).bind (fun x => (WalkMeter.chargeState st (VM.units x.length) 0).bind fun paid =>
        (ReleaseMachine.write dst x (WalkBank.removed 1 v false paid)).map Prod.snd)) := by
  intro state tmp fee b
  rw [seqStep]
  by_cases empty : v.values=[]
  · rw [empty,WalkBank.pop,dif_neg (by simp)];exact .none
  · have pos := List.length_pos_iff.mpr empty
    have room := old.1.values.room (1 : Fin 64) v has
    have bound : v.values.length≤cs := Nat.le_trans room.1 room.2.2.1
    let ix : Fin cs := ⟨WalkBank.endAge v false,by change 0<cs;omega⟩
    let x := v.values.reverse[0]'(by simpa using pos)
    have val : BankStorage.peek v.values ix.val=some x := List.getElem?_eq_getElem _
    have inside : x∈v.values := List.mem_reverse.mp (List.getElem_mem _)
    have size := rowBounds 64 cs 1 st old.1.fits v has x inside
    have off := rowTemp_store s 64 cs (workspace extra)
    have sep (j : Fin cs) : before (state.inside (b.slots j)) tmp := before_symm _ _ (outside_embedding state _ tmp off)
    rw [WalkBank.popTo state fee 1 tmp false f st v old.1.values has pos sep]
    change Option.Rel _ ((if x.length≤520 then _ else none).bind _) _
    rw [if_pos size,show BankStorage.peek v.values 0=some x from val,Option.bind_some,Option.bind_assoc]
    have charge_ := charge i safe refs os f st old (VM.units x.length) 0 (by unfold VM.units;omega)
    rw [←costBody] at charge_
    apply thenStep charge_
    intro paid t _ receipt kept
    have model : t=WalkMeter.paid st (VM.units x.length) 0 := by
      unfold WalkMeter.chargeState at receipt;split at receipt <;> simp_all
    subst t
    let t := WalkMeter.paid st (VM.units x.length) 0
    have original : t.banks[1]?=some v := has
    let row := (state.inside (b.slots ix)).get paid
    let copied := tmp.put paid row
    have held := tempValue i refs os paid t kept.1 row borrow
    have value : BankProgram.decodeRow 520 row=x := copiedValue state (1 : Fin 64) ix paid t v x kept.1.1.values original val
    have short : v.values.length-1<2^64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le ..) bound) cellLimit
    obtain ⟨g,ran,deleted,keep⟩ := WalkBank.endRows_eq state (1 : Fin 64) v.values.length ⟨pos,bound⟩ false copied short
    change Option.Rel _ ((run (WalkBank.endRows state b v.values.length ⟨pos,bound⟩ false) copied).bind _) _
    rw [ran,Option.bind_some]
    have rep := StoreFrame.after_pop state (1 : Fin 64) false copied g t v held.1.values original pos deleted
    have fit := WalkBank.fitRemoved 64 cs 1 t v original held.1.fits false
    have borrowed (slot) (yes : i.borrowed=some slot) : before slot state :=
      beforeStore s 64 cs (workspace extra) slot (borrow slot yes)
    have final := bankChange i refs os copied g t _ _ 1 held borrowed rep fit keep
    have equal : tmp.get g=tmp.get copied := funext (fun j => keep _ (scratchFree state 1 tmp off j))
    have word : valueOf tmp g=x := by change BankProgram.decodeRow 520 (tmp.get g)=_;rw [equal,Layout.get_put];exact value
    exact writeRow i refs os g (WalkBank.removed 1 v false t) _ (rowTemp_store _ _ _ _) final dst x word size borrowed

end RegScript.NanoBase.MountedTrace
