import RegScript.NanoGatherScalar

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open ControlBranch OperandFrame PresentedExecution TapeRefinement WalkHashOps

theorem selectHash (i : Input s extra) (regions : BorrowedRegions i) (r : Layout Width Data)
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (sel : UInt8) (old : holds i refs os f st)
    (pos : Positioned (ports s extra) o pc len os f) (next : Plan (M s extra))
    (finish_ : Bytes → ReleaseMachine.State → Option α) (rel : Frame (M s extra) → α → Prop)
    (done_ : ∀ g x t,ReleaseMachine.source os.head? sel st=some (x,t) →
      valueOf ((data (hashArea s extra)).inside r) g=x → holds i refs os g t → Positioned (ports s extra) o pc len os g →
      (∀ {k} (a : Layout k Data),before a r → ((data (hashArea s extra)).inside a).get g=((data (hashArea s extra)).inside a).get f) →
      Option.Rel rel (eval next g) (finish_ x t)) :
    let w := hashArea s extra
    let row := (data w).inside r
    Option.Rel rel (eval (WalkValue.source (MountedSeed.store s extra) row (by decide)
      (fun n => PresentedWalk.cost s 64 RawSpend.cells (workspace extra) n 0) sel.toNat next) f)
      ((ReleaseMachine.source os.head? sel st).bind fun q => finish_ q.1 q.2) := by
  intro w row
  let slot := (Product.left Data WalkSha.width).inside r
  have align : w.inside slot=row := (Layout.inside_assoc ..).symm
  have get := hashOperand i regions slot refs os f st sel old pos
  rw [show (hashArea s extra).inside slot=row from align] at get
  rw [WalkValue.source_bind]
  have bindLive {p : Frame (M s extra) → Bytes × ReleaseMachine.State → Prop} {x : Option (Frame (M s extra))} {y : Option (Bytes × ReleaseMachine.State)}
      (start : Option.Rel p x y) (good : ∀ g q,y=some q → p g q → Option.Rel rel (eval next g) (finish_ q.1 q.2)) :
      Option.Rel rel (x.bind (eval next)) (y.bind fun q => finish_ q.1 q.2) := by
    cases start with | none => exact .none | some h => exact good _ _ rfl h
  apply bindLive get
  rintro g ⟨x,t⟩ got ⟨v,held,paid,stable,keep⟩
  have place : Positioned (ports s extra) o pc len os g := by
    apply hashSubPosition s extra slot paid g _ (MeterViews.positioned stable pos)
    rw [show (hashArea s extra).inside slot=row from align];exact keep
  apply done_ g x t got v held place
  intro k a disjoint
  have first : ((data w).inside a).get g=((data w).inside a).get paid := funext fun j => keep _ (embedding_before _ _ _ disjoint j)
  exact first.trans (congrArg (fun v => a.get ((Product.left Data WalkSha.width).get v)) (hashRetained s extra stable))

end RegScript.NanoBase.MountedTrace
