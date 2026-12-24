import RegScript.Nano.Hashing.CacheContext
import RegScript.Nano.Mounted.Values
import RegScript.Nano.Meter.MeterViews
import RegScript.Nano.Storage.AgeWrites

namespace RegScript.NanoBase.Layout

theorem inside_assoc (outer : Layout m n) (mid : Layout k m) (inner : Layout j k) :
    (outer.inside mid).inside inner=outer.inside (mid.inside inner) := by
  simp only [inside,Option.bind_assoc]
  congr 1
  cases outer.offset <;> cases mid.offset <;> cases inner.offset <;> simp [Nat.add_assoc]

end RegScript.NanoBase.Layout

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace WalkTransaction OperandFrame CandidateProbe

private abbrev work := WalkTransaction.width+WalkCurve.width

/-- Advance the surrounding interpreter after a transaction opcode. The
opcode may update registers, bank zero and the signature cache. Its
charged frame preserves the witness, transaction, curve and cursor ages. -/
theorem transactionEffect (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (refs os)
    (f g : Frame (Machine (shape tx) s work)) (st t : ReleaseMachine.State)
    (i : Input s (storage (shape tx) work)) (ctx : i.context=Context tx idx)
    (old : holds i refs os f st) (room : t.remaining<2^32) (fits : StoreFrame.fits 64 cells t)
    (stream : t.stream=st.stream) (curve : t.curve=st.curve) (ages : t.ages=st.ages) :
    let sh := shape tx
    let extra := storage sh work
    let span := PresentedExecution.workspace extra
    let outer := PresentedWalk.extension s 64 cells span
    let ext := PresentedExecution.extension s cells extra
    let w := ext.inside (cacheRegion sh)
    let store := PresentedWalk.store s 64 cells span
    StoreHolds (StoreFrame.store 64 cells) (store.get g) t →
    (PresentedWalk.counters s 64 cells span).get g=(fun j => (ExecMeter.encode (ExecMeter.ofState t)).getLsbD j.val) →
    cacheAt w g=t.cache →
    (∃ bill,MeterViews.Stable s 64 cells span f bill ∧ ∀ j,w.localPin j=none →
      StoreFrame.unrelated ((StoreFrame.store 64 cells).embed store) 0 j → g j=bill j) →
    (∀ slot,i.borrowed=some slot → before slot outer ∧ before slot store ∧ before slot (PresentedWalk.meter s 64 cells span)) →
    holds i refs os g t := by
  dsimp only
  intro values counter chosen changes borrowed
  let sh := shape tx
  let extra := storage sh work
  let span := PresentedExecution.workspace extra
  let outer := PresentedWalk.extension s 64 cells span
  let ext := PresentedExecution.extension s cells extra
  let store := PresentedWalk.store s 64 cells span
  let w := ext.inside (cacheRegion sh)
  obtain ⟨bill,stable,keep⟩ := changes
  have zones {k} (p : Layout k (Machine sh s work)) (workOff : before p w) (storeOff : before p store) :
      p.get g=p.get bill := funext fun j => keep _ (workOff j)
        (StoreFrame.stable_outside (StoreFrame.store 64 cells) store (by decide) (valueRow w)
          (fun _ => (valueRow w).pin live) _ (storeOff j))
  have outside {k} (p : Layout k (Machine sh s work)) (h : before p outer) : before p w :=
    outside_embedding ext _ p (outside_embedding outer _ p h)
  have dataOff : before ext store := fun k => PresentedWalk.extension_store s 64 cells span ((Product.right _ extra).pin k)
  have extEq {k} (p : Layout k extra) (apart : before p (cacheRegion sh)) :
      p.get (ext.get g)=p.get (ext.get f) := by
    have compute := zones (ext.inside p) (embedding_before ext _ _ apart) (fun j => dataOff (p.pin j))
    have rest : ext.get bill=ext.get f := by
      unfold ext PresentedExecution.extension;rw [Layout.inside_get,Layout.inside_get,MeterViews.external stable]
    rw [Layout.inside_get,Layout.inside_get,rest] at compute;exact compute
  have origin : Context tx idx (ext.get f) st.cache st.curve := ctx ▸ old.1.context
  have context : i.context (ext.get g) t.cache t.curve := by
    rw [ctx,curve]
    exact contextWithCache tx idx _ _ _ _ _ origin (extEq _ (txBeforeCache sh)) (extEq _ (curveBeforeCache sh))
      ((embeddedCache _ _ _).symm.trans chosen)
  let scan := MountedSeed.scan s extra
  have sc := zones scan (outside _ (PresentedWalk.scanned_extension s 64 cells span)) (PresentedWalk.scanned_store s 64 cells span)
  have agePins : (StoreFrame.ageFile 64 cells).get (store.get g)=(StoreFrame.ageFile 64 cells).get (store.get f) := by
    funext j
    let k := (StoreFrame.ageFile 64 cells).pin j
    have workOff : before store w := outside_embedding ext _ store (before_symm _ _ dataOff)
    have same := keep (store.pin k) (workOff k)
      (StoreFrame.stable_pin store (by decide) (valueRow w) (fun _ => (valueRow w).pin live) k
        (StoreFrame.age_unrelated 0 cells j))
    exact same.trans (MeterViews.storeBit stable k (before_symm _ _ (StoreFrame.age_counters 64 cells) j))
  apply stateEffect s extra i refs os f g st t old (ages.symm ▸ old.1.ages.keep agePins) (congrArg List.length ages)
    values fits counter room stream (sc.trans (MeterViews.scanned stable)) context
  · intro j n h
    let field := PresentedWalk.controlField s 64 cells span j n h
    exact (zones field (outside _ (PresentedWalk.controlField_extension s 64 cells span j n h))
      (PresentedWalk.controlField_store s 64 cells span j n h)).trans (MeterViews.field stable j n h)
  · intro slot installed
    obtain ⟨off,stores,meters⟩ := borrowed slot installed
    exact (zones slot (outside slot off) stores).trans
      (MeterViews.view stable slot (outside_embedding store _ slot stores) meters)

end RegScript.NanoBase.RawSpend
