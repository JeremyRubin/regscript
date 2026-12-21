import RegScript.Nano.Stack.StackPickWrite
import RegScript.Nano.Stack.StackPickPlan
import RegScript.Nano.Mounted.AltPush

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe ControlBranch PresentedExecution ReleaseMachine

private abbrev cs := RawSpend.cells
private theorem capacity : cs=520000 := rfl

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

theorem finishPick (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (v : Bank) (seen : st.banks[0]?=some v) (dst : Nat) (age : Fin cs) (live : age.val<v.values.length) (take : Bool)
    (x : Bytes) (value : valueOf (rowTemp s 64 cs (workspace extra)) f=x) (size : x.length≤520)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) (safe : BorrowedSafe i) :
    let state := MountedSeed.store s extra
    let tmp := rowTemp s 64 cs (workspace extra)
    let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
    let b := StoreFrame.bank (0 : Fin 64) cs
    Option.Rel (holds i refs os) (eval (WalkStack.finishAt state tmp (by decide) fee dst v.values.length b age take) f)
      (WalkStack.resultAt st v take age.val dst x) := by
  intro state tmp fee b
  have borrowed (slot) (h : i.borrowed=some slot) : before slot state := beforeStore s 64 cs (workspace extra) slot (borrow slot h)
  cases take
  · exact writeRow i refs os f st _ (rowTemp_store _ _ _ _) old dst x value size borrowed
  · rw [WalkStack.rollFee state tmp 0 (by decide) fee dst age f st v old.1.values seen,WalkStack.resultAt,if_pos rfl]
    have shape := old.1.values.room (0 : Fin 64) v seen
    have bound : v.values.length≤cs := Nat.le_trans shape.1 shape.2.2.1
    have stride : v.shape.stride≤522 := by unfold BankStorage.Shape.stride;split <;> omega
    have cost := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt live) bound) (show VM.units v.shape.stride≤66 by unfold VM.units;omega)
    have total := Nat.le_trans cost (Nat.mul_le_mul_right 66 (Nat.le_of_eq capacity))
    have charge_ := charge i safe refs os f st old (age.val*VM.units v.shape.stride) 0 (by omega)
    rw [←costBody] at charge_
    apply thenStep charge_
    intro paid t billing receipt kept
    have shapeT : t=WalkMeter.paid st (age.val*VM.units v.shape.stride) 0 := by
      unfold WalkMeter.chargeState at receipt;split at receipt <;>simp_all
    subst t
    let t := WalkMeter.paid st (age.val*VM.units v.shape.stride) 0
    have has : t.banks[0]?=some v := seen
    have short : v.values.length-1<2^64 := by have maximum := Nat.le_trans bound (Nat.le_of_eq capacity);omega
    obtain ⟨g,ran,deletion,keep⟩ := WalkBank.takeRows_eq state (0 : Fin 64) v.values.length age live bound short paid
    rw [ran,Option.bind_some]
    have rep := StoreFrame.after_take state (0 : Fin 64) paid g t v age.val kept.1.1.values has live deletion
    have fits := WalkStack.fitErased 64 cs age.val t v has kept.1.1.fits
    have final := bankChange i refs os paid g t _ _ 0 kept.1 borrowed rep fits keep
    have unchanged : tmp.get g=tmp.get paid := funext (fun k => keep _ (scratchFree state 0 tmp (rowTemp_store s 64 cs (workspace extra)) k))
    rw [costBody] at billing
    have stable := MeterViews.stable s 64 cs (workspace extra) _ 0 f paid billing
    have before := meterKeepsRow s 64 cs (workspace extra) f paid stable
    have read : valueOf tmp g=x := (congrArg (BankProgram.decodeRow 520) (unchanged.trans before)).trans value
    exact writeRow i refs os g (WalkStack.erased v age.val t) _ (rowTemp_store _ _ _ _) final dst x read size borrowed

end RegScript.NanoBase.MountedTrace
