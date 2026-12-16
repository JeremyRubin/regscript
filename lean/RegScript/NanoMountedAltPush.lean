import RegScript.NanoMountedAltPop
import RegScript.NanoStackOperand
import RegScript.NanoAltPushSource

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe TapeRefinement TapeWalk ControlBranch PresentedExecution ReleaseMachine

private abbrev cs := RawSpend.cells
set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

private theorem appendTemp {bs cs m : Nat} (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (tmp : Layout Width m) (fee : Nat → Body m)
    (f : Frame m) (st : ReleaseMachine.State) (v : Bank) (x : Bytes) (off : before tmp state)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v) (value : valueOf tmp f=x) :
    let b := StoreFrame.bank id cs
    let used := min (v.values.length+1) v.shape.capacity
    eval (WalkBank.push state b tmp v.values.length false fee) f=
      if v.shape.accepts x && v.values.length<v.shape.capacity then
        (run (fee (VM.units x.length)) f).bind (WalkBank.placed (state.inside b.count) tmp (WalkBank.rows state b used) used)
      else none := by
  intro b used
  have room := rep.room id v has
  have sorted : (tmp::WalkBank.rows state b used).Pairwise before := by
    refine List.pairwise_cons.mpr ⟨?_,(List.pairwise_cons.mp (WalkBank.rows_apart state id 0 used)).2⟩
    intro row member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    exact outside_embedding _ _ tmp off
  rw [WalkBank.pushPaid state b tmp v.values.length v.shape false fee f (rep.capacity id v has) (rep.width id v has)
    (rep.variableWidth id v has) room.2 room.1 sorted,value]
  simp only [Bool.false_or];rfl

private theorem meterKeepsRow (s : PresentedFrame.Shape) (bs cs w : Nat) (f g : Frame (PresentedWalk.size s bs cs w))
    (stable : MeterViews.Stable s bs cs w f g) : (rowTemp s bs cs w).get g=(rowTemp s bs cs w).get f :=
  MeterViews.view stable _ (outside_embedding (PresentedWalk.store s bs cs w) (StoreFrame.counters bs cs) _ (rowTemp_store s bs cs w))
    (before_symm _ _ (beforeRow s bs cs w _ (before_symm _ _ (PresentedWalk.arithmetic_meter s bs cs w))))

private theorem depositTemp (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (x : Bytes) (value : valueOf (rowTemp s 64 cs (workspace extra)) f=x)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) (safe : BorrowedSafe i) :
    let state := MountedSeed.store s extra
    let tmp := rowTemp s 64 cs (workspace extra)
    let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
    let push := fun (b : BankRegion _ cs) count => WalkBank.push state b tmp count false fee
    Option.Rel (holds i refs os) (eval (WalkValue.withBank state (⟨1,by decide⟩ : Fin 64) push) f) (WalkStack.deposit st x) := by
  intro state tmp fee push
  let id : Fin 64 := ⟨1,by decide⟩
  have off := rowTemp_store s 64 cs (workspace extra)
  rw [WalkStack.bankChoice state id push f st old.1.values,WalkStack.deposit]
  cases seen : st.banks[1]? with
  | none => exact .none
  | some v =>
    simp only [Option.bind_some]
    change Option.Rel _ (eval (WalkBank.push state (StoreFrame.bank id cs) tmp v.values.length false fee) f) _
    rw [appendTemp state id tmp fee f st v x off old.1.values seen value]
    by_cases yes : (v.shape.accepts x && v.values.length<v.shape.capacity)=true
    · rw [if_pos yes,if_pos yes]
      have size : x.length≤520 := by
        have room := (old.1.values.room id v seen).2.2.2
        simp only [BankStorage.Shape.accepts,Bool.and_eq_true,decide_eq_true_eq] at yes;omega
      have met := charge i safe refs os f st old (VM.units x.length) 0 (by unfold VM.units;omega)
      rw [←costBody] at met
      rw [Option.map_eq_bind]
      apply thenStep met
      intro paid t billing receipt kept
      have model : t=WalkMeter.paid st (VM.units x.length) 0 := by unfold WalkMeter.chargeState at receipt;split at receipt <;>simp_all
      subst t
      let t := WalkMeter.paid st (VM.units x.length) 0
      have has : t.banks[id.val]?=some v := seen
      rw [costBody] at billing
      have stable := MeterViews.stable s 64 cs (workspace extra) (VM.units x.length) 0 f paid billing
      have views := meterKeepsRow s 64 cs (workspace extra) f paid stable
      have read : valueOf tmp paid=x := (congrArg (BankProgram.decodeRow 520) views).trans value
      obtain ⟨g,ran,rep,keep⟩ := WalkBank.pushFrom state id tmp paid t v kept.1.1.values has (fun _ => outside_embedding state _ tmp off)
      rw [ran];rw [read] at rep
      have fits := WalkBank.fitInserted 64 cs 1 t v has kept.1.1.fits x size
      exact .some (bankChange i refs os paid g t _ _ id kept.1
        (fun slot h => beforeStore s 64 cs (workspace extra) slot (borrow slot h)) rep fits keep)
    · rw [if_neg yes,if_neg yes];exact .none

/-- TOALT obtains the operand and its possible source debit, then charges
the copy and commits to bank one with no register publication. -/
theorem toAltAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (h : UInt8) (args : Bytes) (pc len w ifs offset : Nat)
    (header : h.toNat/16=11) (tok : reader i pc len refs.length=.atom w (.ordinary h (25::args)))
    (pos : Positioned (ports s extra) origin pc len os f)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (25::args) st) := by
  let state := MountedSeed.store s extra
  let bytes := (ports s extra).bytes
  let tmp := rowTemp s 64 cs (workspace extra)
  let t := {st with code:=[]}
  let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
  let tag := octet f (bytes (pc+2))
  let push := WalkValue.withBank state (⟨1,by decide⟩ : Fin 64) (fun b n => WalkBank.push state b tmp n false fee)
  have start := framedCode i refs os f st old []
  have clear (x : Bytes) (v : ReleaseMachine.State) (got : ReleaseMachine.source os.head? tag t=some (x,v)) : v.code=[] := by
    obtain ⟨amount,rfl⟩ := ConditionLoad.sourceFuel 64 cs (by decide) _ t _ (ready i refs os f t start pos) tag x v got
    rfl
  obtain ⟨arg,route⟩ := stackSelector i ops defs call refs os f st old h 25 args pc len w ifs (by decide) header tok
  rw [route,arg,WalkStack.depositSource host os offset h tag st header clear]
  change Option.Rel _ (eval (.word (bytes (pc+2)) 255 (fun n => WalkValue.source state tmp (by decide) fee n push)) f) _
  rw [TapeInvocation.selectWord _ _ _ _ _ (show number f (bytes (pc+2))=tag.toNat from rfl) (by have := tag.toNat_lt;omega),
    WalkValue.source_bind]
  apply thenStep (readTemp i refs os f t tag start pos safe borrow)
  intro g pair _ _ result
  exact depositTemp i refs os g pair.2 result.2 pair.1 result.1 borrow safe

end RegScript.NanoBase.MountedTrace
