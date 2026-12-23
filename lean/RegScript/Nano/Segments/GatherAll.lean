import RegScript.Nano.Segments.GatherBank
import RegScript.Nano.Segments.SegmentEntry

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeRefinement MeterViews WalkHashOps ControlBranch ReleaseMachine WalkSegments

private abbrev cs := RawSpend.cells

theorem gatherList (i : Input s extra) (regions : BorrowedRegions i) (refs os) (o pc len : Nat) (cap : Nat) (limit : cap≤1024)
    (next : Next (M s extra)) (finish_ : List Bytes → ReleaseMachine.State → Option α) (rel : Frame (M s extra) → α → Prop)
    (tags : Bytes) (at_ : Nat) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (wire : GatherBytes i refs os at_ tags) (code : st.code=tags)
    (boundedCount : tags.length≤64) (held : holds i refs os f st) (pos : Positioned (ports s extra) o pc len os f)
    (done_ : ∀ g qs (t : ReleaseMachine.State),t.code=[] → holds i refs os g t → Positioned (ports s extra) o pc len os g →
      Prefix (hashArea s extra) g qs.flatten → HashRows (hashArea s extra) f g → qs.flatten.length≤cap → qs.length≤64 →
      Option.Rel rel (eval (next qs.flatten.length qs.length) g) (finish_ qs t)) :
    let w := hashArea s extra
    let fee := PresentedWalk.fee s 64 cs (workspace extra)
    Option.Rel rel (eval ((fee.plan (VM.units tags.length)).seq (WalkSegments.gather (MountedSeed.store s extra) ((data w).inside temp) ((data w).inside buffer) (by decide)
      (ports s extra).bytes fee cap next tags.length at_ 0 0)) f)
      ((limitedList os.head? cap tags.length st).bind fun q => finish_ q.1 q.2) := by
  intro w feePlan
  rw [eval,Fee.eval_plan,limitedList_read os.head? cap tags.length st boundedCount,Option.bind_assoc]
  have fee := segmentFee i regions refs os f st held (VM.units tags.length) (by unfold VM.units;omega)
  have join {x : Option (Frame (M s extra))} {y : Option (Unit × ReleaseMachine.State)}
      {a : Frame (M s extra) → Option (Frame (M s extra))} {b : (Unit × ReleaseMachine.State) → Option α}
      (first : Option.Rel (fun g (q : Unit × ReleaseMachine.State) => holds i refs os g q.2 ∧ Stable s 64 cs (workspace extra) f g) x y)
      (cont : ∀ g t,y=some t → holds i refs os g t.2 → Stable s 64 cs (workspace extra) f g → Option.Rel rel (a g) (b t)) :
      Option.Rel rel (x.bind a) (y.bind b) := by cases first with | none => exact .none | some h => exact cont _ _ rfl h.1 h.2
  apply join fee
  rintro g ⟨_,t⟩ got old stable
  have codeT : t.code=tags := by
    unfold debit at got
    split at got
    · cases got;exact code
    · contradiction
  simp only [Option.bind_assoc,Option.bind_map,Function.comp_def]
  have input : Prefix w g [] := by intro j within;simp at within
  have all := hashRetained s extra stable
  have keep {k : Nat} (a : Layout k Data) : ((data w).inside a).get g=((data w).inside a).get f :=
    congrArg (fun v => a.get ((Product.left Data WalkSha.width).get v)) all
  apply gatherFold i regions refs os o pc len cap limit (bulkSegments i regions refs os o pc len) next finish_ rel tags at_ g t []
    wire codeT (by simp) old (MeterViews.positioned stable pos) input (by simp)
  intro z qs u empty out place prefix_ rows small count_
  exact done_ z qs u empty out place prefix_ (HashRows.trans ⟨keep node,keep indexRow⟩ rows) small count_

theorem gatherAll (i : Input s extra) (regions : BorrowedRegions i) (refs os) (o pc len : Nat) (cap : Nat) (limit : cap≤1024)
    (next : Next (M s extra)) (finish_ : List Bytes → ReleaseMachine.State → Option α) (rel : Frame (M s extra) → α → Prop)
    (count : UInt8) (tags : Bytes) (at_ : Nat) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (wire : GatherBytes i refs os at_ (count::tags)) (code : st.code=count::tags) (size : count.toNat=tags.length)
    (boundedCount : tags.length≤64) (held : holds i refs os f st) (pos : Positioned (ports s extra) o pc len os f)
    (done_ : ∀ g qs (t : ReleaseMachine.State),t.code=[] → holds i refs os g t → Positioned (ports s extra) o pc len os g →
      Prefix (hashArea s extra) g qs.flatten → HashRows (hashArea s extra) f g → qs.flatten.length≤cap → qs.length≤64 →
      Option.Rel rel (eval (next qs.flatten.length qs.length) g) (finish_ qs t)) :
    let w := hashArea s extra
    Option.Rel rel (eval (WalkSegments.plan (MountedSeed.store s extra) ((data w).inside temp) ((data w).inside buffer) (by decide)
      (ports s extra).bytes (PresentedWalk.fee s 64 cs (workspace extra)) at_ (at_+1+tags.length) cap next) f)
      ((limited os.head? cap st).bind fun q => finish_ q.1 q.2) := by
  intro w
  have read := wire f st held 0 (by simp)
  rw [Nat.add_zero] at read
  have byte : TapeInvocation.readWord f ((ports s extra).bytes at_)=count.toNat := congrArg UInt8.toNat read
  rw [WalkSegments.plan,TapeInvocation.selectWord _ 64 count.toNat _ f byte (by omega),size,if_pos rfl,
    limited_tail os.head? cap st count tags code,size]
  exact gatherList i regions refs os o pc len cap limit next finish_ rel tags (at_+1) f
    {st with code:=tags} wire.tail rfl boundedCount (framedCode i refs os f st held tags) pos done_

end RegScript.NanoBase.MountedTrace
