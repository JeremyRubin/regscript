import RegScript.Nano.Transaction.Route
import RegScript.Nano.Storage.BorrowedRegions
import RegScript.Nano.Mounted.Operand
import RegScript.Nano.Mounted.Row

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement MeterViews

private abbrev cs := RawSpend.cells

/-- A temporary row may change without disturbing authenticated input,
machine state, control frames, or the persistent transaction cache. -/
structure Temporary (s : PresentedFrame.Shape) (extra : Nat) (p : Layout k (M s extra)) : Prop where
  outside : ∀ {n} (l : Layout n (M s extra)),before l (PresentedWalk.extension s 64 cs (workspace extra)) → before l p
  context : before (extension s cs extra) p

theorem Temporary.inside {p : Layout k (M s extra)} (tmp : Temporary s extra p) (sub : Layout j k) :
    Temporary s extra (p.inside sub) :=
  ⟨fun l h => outside_embedding _ _ _ (tmp.outside l h),outside_embedding _ _ _ tmp.context⟩

theorem numberTemporary (s : PresentedFrame.Shape) (extra : Nat) : Temporary s extra (numbers s cs extra) := by
  constructor
  · intro n l off
    exact outside_embedding _ _ _ (outside_embedding _ _ _ (outside_embedding _ _ _ off))
  · apply outside_embedding;apply outside_embedding;apply embedding_before
    apply before_symm
    intro j;simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt]

theorem fieldTemporary (s : PresentedFrame.Shape) (extra : Nat) : Temporary s extra (fieldArea s cs extra) :=
  (numberTemporary ..).inside _

theorem reductionTemporary (s : PresentedFrame.Shape) (extra : Nat) : Temporary s extra (reductionArea s cs extra) :=
  (numberTemporary ..).inside _

theorem Temporary.store {p : Layout k (M s extra)} (tmp : Temporary s extra p) :
    before (MountedSeed.store s extra) p :=
  tmp.outside _ (before_symm _ _ (PresentedWalk.extension_store s 64 cs (workspace extra)))

theorem Temporary.meter {p : Layout k (M s extra)} (tmp : Temporary s extra p) {f g : Frame (M s extra)}
    (stable : Stable s 64 cs (workspace extra) f g) : p.get g=p.get f :=
  view stable p (before_symm _ _ (fun j => tmp.store ((StoreFrame.counters 64 cs).pin j)))
    (before_symm _ _ (tmp.outside _ (before_symm _ _ (PresentedWalk.extension_meter s 64 cs (workspace extra)))))

set_option allowUnsafeReducibility true
attribute [local irreducible] StoreFrame.size RawSpend.cells PresentedScan.size MeteredCall.Size

theorem Temporary.holds {p : Layout k (M s extra)} (tmp : Temporary s extra p) (i : Input s extra) (regions : BorrowedRegions i)
    (refs os) (f g : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (keep : ∀ j,p.localPin j=none → g j=f j) : holds i refs os g st := by
  let w := workspace extra
  have read {n} (l : Layout n (M s extra)) (off : before l p) : l.get g=l.get f := funext fun j => keep _ (off j)
  have saved := read _ tmp.store
  have lanes := congrArg (StoreFrame.counters 64 cs).get saved
  exact stateEffect s extra i refs os f g st st old (saved.symm ▸ old.1.ages) rfl
    (saved.symm ▸ old.1.values) old.1.fits (lanes.trans old.1.counters) old.1.room rfl
    (read _ (tmp.outside _ (PresentedWalk.scanned_extension s 64 cs w)))
    ((read _ tmp.context).symm ▸ old.1.context)
    (fun j n h => read _ (tmp.outside _ (PresentedWalk.controlField_extension s 64 cs w j n h)))
    (fun slot used => read _ (tmp.outside _ (regions.transaction slot used).1))

theorem Temporary.operand {row : Layout Width (M s extra)} (tmp : Temporary s extra row) (i : Input s extra)
    (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (sel : UInt8)
    (old : MountedTrace.holds i refs os f st) (pos : Positioned (ports s extra) origin pc len os f) :
    Option.Rel (fun g (v : Bytes × ReleaseMachine.State) => valueOf row g=v.1 ∧ MountedTrace.holds i refs os g v.2 ∧
      ∃ paid,Stable s 64 cs (workspace extra) f paid ∧ ∀ j,row.localPin j=none → g j=paid j)
      (eval (WalkValue.source (MountedSeed.store s extra) row (by decide)
        (PresentedWalk.fee s 64 cs (workspace extra)) sel.toNat (.action .skip)) f)
      (ReleaseMachine.source os.head? sel st) := by
  rw [WalkValue.source_fee]
  exact MountedTrace.operand i row refs os f st sel old pos regions.meter tmp.store
    (tmp.outside _ (PresentedWalk.scanned_extension s 64 cs (workspace extra))) tmp.context
    (fun j n b => tmp.outside _ (PresentedWalk.controlField_extension s 64 cs (workspace extra) j n b))
    (fun slot used => tmp.outside _ (regions.transaction slot used).1)

theorem fieldEmit (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (dst : Nat) (map : RowSource (Width+Width)) (v : Bytes)
    (encoded : (fun j => (map j).read ((WalkFields.inputs (fieldArea s cs extra)).get f))=BankProgram.encodeValue 520 v)
    (fit : v.length≤520) :
    Option.Rel (holds i refs os)
      (eval (WalkFields.emit (MountedSeed.store s extra) (fieldArea s cs extra) (by decide) dst map) f)
      ((ReleaseMachine.write dst v st).map Prod.snd) := by
  let area := fieldArea s cs extra
  let src := WalkFields.inputs area
  let out := WalkFields.output area
  have tmp : Temporary s extra out := (fieldTemporary s extra).inside _
  have sep : before src out := embedding_before area _ _ (by
    intro k;simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt k.isLt])
  have fill := Layout.load_all src out sep map f
  rw [encoded] at fill
  rw [WalkFields.emit,eval,Layout.eval_loadPlan,fill,Option.bind_some]
  let g := out.put f (BankProgram.encodeValue 520 v)
  have held := tmp.holds i regions refs os f g st old (fun j h => by simp only [g,Layout.put,h])
  have dec : valueOf out g=v := by
    rw [valueOf,show out.get g=BankProgram.encodeValue 520 v from Layout.get_put ..,BankProgram.decode_encode _ _ fit fit]
  exact writeRow i refs os g st out (before_symm _ _ tmp.store) held dst v dec fit regions.store

end RegScript.NanoBase.MountedTrace
