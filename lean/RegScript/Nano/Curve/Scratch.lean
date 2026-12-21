import RegScript.Nano.Curve.Context
import RegScript.Nano.Mounted.Operand
import RegScript.Nano.Mounted.Equal

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open MountedTrace TransactionFields CandidateProbe OperandFrame ControlBranch TapeRefinement

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

private abbrev extra := TransactionArm.extra
private abbrev span := TransactionArm.span

def curveRow (t : Shape) (s : PresentedFrame.Shape) (index : Fin 3) := WalkCurve.argument (curveState t s) index

theorem beforeCurve (t : Shape) (s : PresentedFrame.Shape) (l : Layout n (TransactionArm.M t s))
    (off : before l (PresentedWalk.extension s 64 cells (span t))) : before l (curveState t s) :=
  outside_embedding (PresentedExecution.extension s cells (extra t)) _ l (outside_embedding _ _ l off)

theorem beforeCurveRow (t : Shape) (s : PresentedFrame.Shape) (index : Fin 3) (l : Layout n (TransactionArm.M t s))
    (off : before l (PresentedWalk.extension s 64 cells (span t))) : before l (curveRow t s index) :=
  outside_embedding (curveState t s) _ l (beforeCurve t s l off)

theorem curveAfterFee (t : Shape) (s : PresentedFrame.Shape) (f g : Frame (TransactionArm.M t s))
    (stable : MeterViews.Stable s 64 cells (span t) f g) : (curveState t s).get g=(curveState t s).get f := by
  have h := MeterViews.external stable
  simp only [curveState,PresentedExecution.extension,Layout.inside_get,h]

theorem rowAfterFee (t : Shape) (s : PresentedFrame.Shape) (i : Fin 3) (f g : Frame (TransactionArm.M t s))
    (stable : MeterViews.Stable s 64 cells (span t) f g) : (curveRow t s i).get g=(curveRow t s i).get f := by
  simp only [curveRow,WalkCurve.argument,Layout.inside_get,curveAfterFee t s f g stable]

theorem scratchContext (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (index : Fin 3)
    (f g : Frame (TransactionArm.M (shape tx) s)) (ca d)
    (old : Context tx idx ((PresentedExecution.extension s cells (extra (shape tx))).get f) ca d)
    (keep : ∀ j,(curveRow (shape tx) s index).localPin j=none → g j=f j) :
    Context tx idx ((PresentedExecution.extension s cells (extra (shape tx))).get g) ca d := by
  let t := shape tx
  let c := curveState t s
  let ext := PresentedExecution.extension s cells (extra t)
  let row := curveRow t s index
  have same {n} (l : Layout n (TransactionArm.M t s)) (off : before l row) : l.get g=l.get f :=
    funext fun j => keep _ (off j)
  have inside {n} (l : Layout n (extra t)) (off : before l (curveRegion t)) : l.get (ext.get g)=l.get (ext.get f) := by
    have compare := same (ext.inside l) (outside_embedding c _ _ (embedding_before ext l (curveRegion t) off))
    rw [Layout.inside_get,Layout.inside_get] at compare;exact compare
  have txEq := inside _ (outside_embedding _ _ _ (leftBeforeRight (total t*8) _) : before (txRegion t) (curveRegion t))
  have cache := sameCache (cacheRegion t) (ext.get g) (ext.get f) (inside _ (before_symm _ _ (curveBeforeCache t)))
  have selected := WalkCurve.sameStored c f g d (selectedCurve tx idx s f _ _ old)
    (same _ (before_symm _ _ (WalkCurve.arg_before_mode c index))) (same _ (before_symm _ _ (WalkCurve.arg_before_parameters c index)))
  have inner := (WalkCurve.insideStored ext (curveRegion t) g d).mp selected
  refine ⟨txEq.trans old.1,cache.trans old.2.1,?_⟩
  cases d <;>exact inner

/-- Three operand fetches can reuse the real register, bank and ordinal
selector. Each preserves the earlier arguments, tape and live cursor. -/
theorem curveRead (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (refs os)
    (i : Input s (extra (shape tx))) (ctx : i.context=Context tx idx) (index : Fin 3)
    (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (pos : Positioned (ports s (extra (shape tx))) base pc len os f) (sel : UInt8) (safe : BorrowedSafe i)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells (span (shape tx)))) :
    let t := shape tx
    let row := curveRow t s index
    let p := TransactionArm.ports t s
    Option.Rel (fun g (v : Bytes × ReleaseMachine.State) => valueOf row g=v.1 ∧ holds i refs os g v.2 ∧
      Positioned (ports s (extra t)) base pc len os g ∧ p.source.get g=p.source.get f ∧
      ∀ other : Fin 3,other≠index → (curveRow t s other).get g=(curveRow t s other).get f)
      (eval (WalkValue.source p.store row (by decide) p.fee sel.toNat (.action .skip)) f)
      (ReleaseMachine.source os.head? sel st) := by
  dsimp only
  let t := shape tx;let row := curveRow t s index;let p := TransactionArm.ports t s
  let ext := PresentedExecution.extension s cells (extra t)
  let c := curveState t s
  have sc := beforeCurveRow t s index _ (PresentedWalk.scanned_extension s 64 cells (span t))
  have grid := beforeCurveRow t s index _ (before_symm _ _ (PresentedWalk.extension_store s 64 cells (span t)))
  have ctl (j n) (b : j+n≤162+8*RoutineDepth.repeatLimit) := beforeCurveRow t s index _ (PresentedWalk.controlField_extension s 64 cells (span t) j n b)
  have read := operandWithContext i row refs os f st sel old pos safe grid sc (fun g bill fixed keep => by
    have eq : ext.get bill=ext.get f := by
      simp only [ext,PresentedExecution.extension,Layout.inside_get];apply congrArg;exact MeterViews.external fixed
    apply ctx ▸ scratchContext s tx idx index bill g st.cache st.curve _ keep
    exact eq ▸ ctx ▸ old.1.context) ctl (fun l hit => beforeCurveRow t s index l (borrow l hit))
  have lift {α β : Type} {x : Option α} {y : Option β} {r q : α → β → Prop} (hit : Option.Rel r x y)
      (post : ∀ a b,r a b → q a b) : Option.Rel q x y := by cases hit with | none => exact .none | some h => exact .some (post _ _ h)
  erw [WalkValue.source_fee s 64 cells (PresentedExecution.workspace (extra t))]
  apply lift read
  intro g v seen
  obtain ⟨value,held,bill,stable,keep⟩ := seen
  refine ⟨value,held,operandPosition s (extra t) row f bill _ pos stable keep grid ctl,?_,?_⟩
  · exact (funext fun k => keep _ (sc k)).trans (MeterViews.scanned stable)
  · intro other different
    have apart := WalkCurve.distinct_args c other index different
    exact (funext fun k => keep _ (apart k)).trans (rowAfterFee t s other f bill stable)

end RegScript.NanoBase.RawSpend
