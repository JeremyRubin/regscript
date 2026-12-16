import RegScript.NanoMountedBankCount
import RegScript.NanoMountedBankChange
import RegScript.NanoBankPushEffect
import RegScript.NanoMountedMeter

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeRefinement TapeWalk ControlBranch ReleaseMachine

private abbrev cs := RawSpend.cells

private theorem thenMap {x : Option α} {y : Option β} (rel : Option.Rel r x y) (left : α → Option γ) (right : β → δ)
    (kept : ∀ a b,y=some b → r a b → Option.Rel q (left a) (some (right b))) :
    Option.Rel q (x.bind left) (y.map right) := by
  cases rel with
  | none => exact .none
  | some h => exact kept _ _ rfl h

private theorem costBody (s : PresentedFrame.Shape) (bs cs w fuel : Nat) (f : Frame (PresentedWalk.size s bs cs w)) :
    run (PresentedWalk.cost s bs cs w fuel 0) f=eval (PresentedWalk.costPlan s bs cs w fuel 0) f :=
  ControlBranch.correct (PresentedWalk.costPlan s bs cs w fuel 0) f

/-- Both WRITE and PUSH on either bank encoding execute on the actual
mounted rows. Their fee, append or evict decision and entire recursive
machine poststate agree for installed, missing and full banks. -/
theorem pushAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (start : holds i refs os f st)
    (pc len w ifs dst kind id : Nat) (age : Option (UInt8 × Nat)) (overwrite : Bool)
    (tok : reader i pc len refs.length=.atom w (.bank dst kind id age)) (code : WalkBank.family kind=if overwrite then 1 else 2)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra)) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      ((ReleaseMachine.bankOp os.head? dst kind id age st).map Prod.snd) := by
  let work := workspace extra
  let state := MountedSeed.store s extra
  let bytes := (ports s extra).bytes
  let fee := fun n => PresentedWalk.cost s 64 cs work n 0
  obtain ⟨valid,_,_,_,_,_,route⟩ := namedBank i ops defs call refs os f st start pc len w ifs dst kind id age tok
  rw [route,code]
  let r : Fin 15 := ⟨dst,valid⟩
  let reg := state.inside ((StoreFrame.store 64 cs).register r)
  cases seen : st.banks[id]? with
  | none =>
    rw [WalkBank.use_missing state bytes fee reg _ pc w _ id f st start.1.values seen,missingBank _ _ _ _ _ _ valid seen]
    exact .none
  | some v =>
    have bounded : id<64 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp seen).1 (bankCountBound _ _ st start.1.fits)
    let bid : Fin 64 := ⟨id,bounded⟩
    let x := st.registers r
    rw [WalkBank.pushPlan state bytes fee bid r pc w _ overwrite f st v start.1.values seen,
      WalkBank.push_source id v r st kind os.head? age code seen]
    by_cases accepted : (v.shape.accepts x && (overwrite || v.values.length<v.shape.capacity))=true
    · rw [if_pos accepted,if_pos accepted]
      have fit := start.1.fits
      simp only [StoreFrame.fits,Bool.and_eq_true,List.all_eq_true] at fit
      have size : x.length≤520 := by simpa [x] using fit.1.2 r (List.mem_finRange r)
      have fuel : VM.units x.length<2^32 := by unfold VM.units;omega
      have paid := charge i safe refs os f st start (VM.units x.length) 0 fuel
      rw [←costBody] at paid
      apply thenMap paid
      intro g t charged ok
      have model : t=WalkMeter.paid st (VM.units x.length) 0 := by
        unfold WalkMeter.chargeState at charged;split at charged <;> simp_all
      subst t
      let t := WalkMeter.paid st (VM.units x.length) 0
      have has : t.banks[id]?=some v := seen
      obtain ⟨last,ran,rep,unchanged⟩ := WalkBank.push_effect state bid r g t v ok.1.1.values has
      rw [ran]
      have bounds := WalkBank.fitInserted 64 cs id t v has ok.1.1.fits x size
      exact .some (bankChange i refs os g last t _ _ bid ok.1 borrow rep bounds unchanged)
    · rw [if_neg accepted,if_neg accepted]; exact .none

end RegScript.NanoBase.MountedTrace
