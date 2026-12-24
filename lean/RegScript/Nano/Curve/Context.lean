import RegScript.Nano.Curve.Save
import RegScript.Nano.Transaction.Installation

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace OperandFrame

set_option allowUnsafeReducibility true
attribute [local irreducible] StoreFrame.size PresentedScan.cap PresentedScan.size RawSpend.cells MeteredCall.Size

private abbrev work := WalkTransaction.width+WalkCurve.width

def curveState (t : Shape) (s : PresentedFrame.Shape) :=
  (PresentedExecution.extension s cells (storage t work)).inside (curveRegion t)

theorem selectedCurve (tx : Host.Tx) (idx : UInt32) (s : PresentedFrame.Shape) (f : Frame (Machine (shape tx) s work))
    (ca d) (ctx : Context tx idx ((PresentedExecution.extension s cells (storage (shape tx) work)).get f) ca d) :
    WalkCurve.Stored (curveState (shape tx) s) f d := by
  apply (WalkCurve.insideStored ..).mpr
  cases d <;> exact ctx.2.2

/-- A LOADCURVE update or a signature temporary may modify its curve
region after the charge. All transaction/cache, directory, meter and
register/bank lanes remain represented throughout the change. -/
theorem curveChange (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (refs os)
    (f g : Frame (Machine (shape tx) s work)) (st : ReleaseMachine.State) (d : VM.Domain)
    (i : Input s (storage (shape tx) work)) (ctx : i.context=Context tx idx) (old : holds i refs os f st)
    (chosen : WalkCurve.Stored (curveState (shape tx) s) g d)
    (keep : ∀ j,(curveState (shape tx) s).localPin j=none → g j=f j)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells (TransactionArm.span (shape tx)))) :
    holds i refs os g {st with curve:=d} := by
  let sh := shape tx
  let extra := storage sh work
  let span := PresentedExecution.workspace extra
  let outer := PresentedWalk.extension s 64 cells span
  let ext := PresentedExecution.extension s cells extra
  let c := curveState sh s
  have unchanged {n} (p : Layout n (Machine sh s work)) (off : before p c) : p.get g=p.get f :=
    funext fun j => keep _ (off j)
  have away {n} (p : Layout n (Machine sh s work)) (off : before p outer) : p.get g=p.get f :=
    unchanged p (outside_embedding ext _ p (outside_embedding outer _ p off))
  have store := away _ (before_symm _ _ (PresentedWalk.extension_store s 64 cells span))
  have meter := congrArg (fun v => (StoreFrame.counters 64 cells).get v) store
  have state : StoreHolds (StoreFrame.store 64 cells) ((MountedSeed.store s extra).get g) {st with curve:=d} := by
    change StoreHolds _ ((PresentedWalk.store s 64 cells span).get g) _
    exact (congrArg (fun v => StoreHolds (StoreFrame.store 64 cells) v {st with curve:=d}) store).mpr
      (ArithmeticCall.preservedStore old.1.values _ rfl rfl)
  have origin : Context tx idx (ext.get f) st.cache st.curve := ctx ▸ old.1.context
  have inside {n} (p : Layout n extra) (off : before p (curveRegion sh)) : p.get (ext.get g)=p.get (ext.get f) := by
    have compare := unchanged (ext.inside p) (embedding_before ext p (curveRegion sh) off)
    rw [Layout.inside_get,Layout.inside_get] at compare;exact compare
  have txEq := inside _ (outside_embedding _ _ _ (leftBeforeRight (total sh*8) work) : before (txRegion sh) (curveRegion sh))
  have cache := sameCache (cacheRegion sh) (ext.get g) (ext.get f) (inside _ (before_symm _ _ (curveBeforeCache sh)))
  have context : Context tx idx (ext.get g) st.cache d := by
    refine ⟨txEq.trans origin.1,cache.trans origin.2.1,?_⟩
    have current := (WalkCurve.insideStored ext (curveRegion sh) g d).mp chosen
    cases d <;>exact current
  exact stateEffect s extra i refs os f g st _ old (old.1.ages.keep (congrArg (StoreFrame.ageFile 64 cells).get store)) rfl
    state old.1.fits (meter.trans old.1.counters) old.1.room
    rfl (away _ (PresentedWalk.scanned_extension s 64 cells span)) (ctx ▸ context)
    (fun j n h => away _ (PresentedWalk.controlField_extension s 64 cells span j n h))
    (fun slot exists_ => away slot (borrow slot exists_))

end RegScript.NanoBase.RawSpend
