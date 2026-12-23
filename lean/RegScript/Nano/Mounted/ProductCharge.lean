import RegScript.Nano.Mounted.Product
import RegScript.Nano.Values.FieldCharge
import RegScript.Nano.Mounted.Depth

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement ProductALU
private abbrev cs := RawSpend.cells

private theorem sameRead (p : Inputs n cells) (f g : Frame n) (st : ReleaseMachine.State)
    (ord : Option Nat) (a : Holds p f st ord) (b : Holds p g st ord) :
    readAt p g=readAt p f := by
  funext sel
  have eq := (readAt_eq p g st ord b sel []).symm.trans (readAt_eq p f st ord a sel [])
  simpa [Function.comp_def] using congrArg (Option.map Prod.fst) eq

private theorem paidProduct (acc : Bool) (lo hi : Nat) (st : ReleaseMachine.State)
    (read : Fin 4 → Option UInt64) (good : hi<16) :
    execute acc lo hi st read =
      (WalkMeter.chargeState {st with code:=[]} (if acc then 2 else 1) 0).bind fun paid =>
        (ProductALU.result acc read).bind (publish lo hi paid) := by
  simp only [ProductALU.execute,guard,if_pos good,pure,bind,Option.bind_some,ReleaseMachine.debit,
    WalkMeter.chargeState,WalkMeter.paid,Nat.add_zero]
  repeat' first | rfl | split

theorem productOperation (i : Input s extra) (regions : BorrowedRegions i) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (pos : Positioned (ports s extra) origin pc len os f)
    (area : Layout ProductALU.width (M s extra)) (tmp : Temporary s extra area)
    (acc : Bool) (lo hi start : Nat) (tags : Fin 4 → UInt8)
    (wire : ∀ j ∈ indices acc, octet f ((ports s extra).bytes (start+j.val))=tags j) :
    let p := PresentedExecution.ports s cs extra
    let reader := (ArithmeticCall.args 64 cs (by decide)).left
    Option.Rel (holds i refs os)
      (eval (operation p.store area (by decide) p.fee
        (fun j => (ports s extra).bytes (start+j.val)) acc lo hi) f)
      (execute acc lo hi st (readAt reader (p.store.get f) ∘ tags)) := by
  intro p reader
  rw [operation]
  by_cases good : hi<16
  · rw [if_pos good,eval,Fee.eval_plan,paidProduct _ _ _ _ _ good]
    apply fieldBind _ _ (fieldCharge i regions.meter refs os f {st with code:=[]}
      (framedCode i refs os f st old []) (if acc then 2 else 1) (by split <;> decide))
    rintro g paid charge ⟨held,stable⟩
    have shape : paid=WalkMeter.paid {st with code:=[]} (if acc then 2 else 1) 0 := by
      generalize (if acc then 2 else 1 : Nat) = n at charge ⊢
      unfold WalkMeter.chargeState at charge
      split at charge <;> first | contradiction | exact (Option.some.inj charge).symm
    subst paid
    have initial : Holds reader (p.store.get f) st os.head? :=
      old.1.values.reader _ (by decide) _ _ _ _ pos.ordinal
    have after : Holds reader (p.store.get g) (WalkMeter.paid {st with code:=[]} (if acc then 2 else 1) 0) os.head? :=
      held.1.values.reader _ (by decide) _ _ _ _ (MeterViews.positioned stable pos).ordinal
    have same := sameRead reader _ _ st _ initial (after.sameStore rfl rfl)
    let code := fun j : Fin 4 => (ports s extra).bytes (start+j.val)
    have now : ∀ j ∈ indices acc, octet g (code j)=tags j := by
      intro j used
      rw [←wire j used]
      exact congrArg UInt8.ofBitVec (congrArg bits (funext fun k =>
        congrFun (MeterViews.scanned stable) (PresentedWalk.wire s (start+j.val) k)))
    have clean := tmp.outside _ (PresentedWalk.scanned_extension s 64 cs (workspace extra))
    have step := evaluate_eq acc p.store reader area code g tags now tmp.store
      (fun j k => clean (PresentedWalk.wire s (start+j.val) k))
    dsimp only at step
    rw [same] at step
    rw [eval]
    cases ran : eval (evaluate acc p.store reader area code) g with
    | none =>
      rw [ran] at step
      rw [step]
      exact .none
    | some z =>
      rw [ran] at step
      exact productEmit i regions refs os z _ (tmp.holds i regions refs os g z _ held step.2)
        rfl _ (tmp.inside output) lo hi acc _ step.1
  · rw [if_neg good]
    simp only [ProductALU.execute,guard,if_neg good,bind,failure,Option.bind_none]
    exact .none

end RegScript.NanoBase.MountedTrace
