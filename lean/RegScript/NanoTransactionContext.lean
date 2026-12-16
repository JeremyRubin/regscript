import RegScript.NanoRawVerifier
import RegScript.NanoCryptoState

set_option maxRecDepth 8192

namespace RegScript.NanoBase.RawSpend
open OperandFrame TransactionFields

private abbrev work := WalkTransaction.width+WalkCurve.width

/-- Local coordinates for the three persistent parts of the public
extension. The transaction bytes sit outside both crypto work areas. -/
def txRegion (t : TransactionFields.Shape) := Product.left (total t*8) work
def cryptoRegion (t : TransactionFields.Shape) := Product.right (total t*8) work
def cacheRegion (t : TransactionFields.Shape) := (cryptoRegion t).inside (Product.left WalkTransaction.width WalkCurve.width)
def curveRegion (t : TransactionFields.Shape) := (cryptoRegion t).inside (Product.right WalkTransaction.width WalkCurve.width)

private theorem both (t : TransactionFields.Shape) (d : Layout (storage t work) m) (f : Frame m) :
    d.get (cryptoInit ((d.inside (cryptoRegion t)).inside (Product.left WalkTransaction.width WalkCurve.width))
      ((d.inside (cryptoRegion t)).inside (Product.right WalkTransaction.width WalkCurve.width)) f)=
      cryptoInit (cacheRegion t) (curveRegion t) (d.get f) := by
  simp only [cryptoInit,WalkTransaction.cacheFrame,WalkTransaction.cacheState,WalkCurve.initialFrame,WalkCurve.mode,
    cacheRegion,curveRegion,Layout.inside_put,Layout.inside_get,Layout.get_put]

private theorem keep (a : Layout n m) (b : Layout k m) (h : before a b) (f : Frame m) (v : Frame k) :
    a.get (b.put f v)=a.get f := by
  funext j;simp [Layout.get,Layout.put,h j]

theorem extension_input (tx : Host.Tx) (id : UInt32) (stream item control : Bytes) (ann : Option Bytes) (ticks : UInt32)
    (scriptBits : Frame (8*(PresentedFrame.forWidth 34 stream item control ann).candidate.script)) :
    let t := TransactionFields.shape tx
    let p := PresentedFrame.forWidth 34 stream item control ann
    let ext := PresentedExecution.extension p cells (storage t work)
    let initial := cryptoFrame t p ((script t p work).put (input tx id stream item control ann ticks work) scriptBits)
    ext.get initial=cryptoInit (cacheRegion t) (curveRegion t) ((txRegion t).put (fun _ => false) (encode tx id)) := by
  let t := TransactionFields.shape tx
  let p := PresentedFrame.forWidth 34 stream item control ann
  let w := PresentedExecution.workspace (storage t work)
  let ext := PresentedExecution.extension p cells (storage t work)
  let sc := PresentedWalk.scanned p 64 cells w
  have disjoint : before ext sc := fun i => before_symm _ _ (PresentedWalk.scanned_extension p 64 cells w) ((Product.right _ _).pin i)
  have outside : before ext (script t p work) := outside_embedding _ _ ext (outside_embedding sc _ ext disjoint)
  let f := input tx id stream item control ann ticks work
  change ext.get (cryptoInit _ _ ((script t p work).put f scriptBits))=_
  apply (both t ext ((script t p work).put f scriptBits)).trans
  rw [keep ext _ outside]
  apply congrArg (cryptoInit (cacheRegion t) (curveRegion t))
  change ext.get ((ext.inside (txRegion t)).put (sc.put (fun _ => false) _) _) = _
  rw [Layout.inside_put,Layout.get_put,keep ext sc disjoint]
  rfl

private theorem leftBeforeRight (n k : Nat) : before (Product.left n k) (Product.right n k) :=
  fun j => by simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt]

/-- Interpret the persistent public wires independently of every
temporary used by signature verification or hash compression. -/
def Context (tx : Host.Tx) (idx : UInt32) (f : Frame (storage (shape tx) work))
    (cache : CSource.Sighash.Cache) (curve : VM.Domain) : Prop :=
  let t := shape tx
  let w := cacheRegion t
  let c := curveRegion t
  (txRegion t).get f=encode tx idx ∧
    SiteCache.physical (WalkTransaction.site w) (WalkTransaction.mask w) (WalkTransaction.slot w) f=cache ∧
    match curve with
    | .named id => (WalkCurve.mode c).get f=fun j => id.val.testBit j.val
    | .explicit width fields =>
      ∃ fit : width≤66, 0<width ∧ (WalkCurve.mode c).get f=(fun j => (width+1).testBit j.val) ∧
      fields=List.ofFn fun k : Fin (6*width) => ⟨CandidateProbe.bits fun bit =>
        f ((WalkCurve.parameters c).pin ⟨8*k.val+bit.val,by have := k.isLt; have := bit.isLt; omega⟩)⟩

private theorem sameCache (w : Layout WalkTransaction.width n) (f g : Frame n) (same : w.get f=w.get g) :
    SiteCache.physical (WalkTransaction.site w) (WalkTransaction.mask w) (WalkTransaction.slot w) f=
    SiteCache.physical (WalkTransaction.site w) (WalkTransaction.mask w) (WalkTransaction.slot w) g := by
  have field (start n : Nat) (fit : start+n≤WalkTransaction.stateWidth) :=
    congrArg (fun v => (Layout.slice start fit : Layout n WalkTransaction.stateWidth).get
      ((Product.left WalkTransaction.stateWidth WalkSha.width).get v)) same
  have site : (WalkTransaction.site w).get f=(WalkTransaction.site w).get g := field 0 32 (by decide)
  have mask : (WalkTransaction.mask w).get f=(WalkTransaction.mask w).get g := field 32 8 (by decide)
  have slot (i) : (WalkTransaction.slot w i).get f=(WalkTransaction.slot w i).get g :=
    field (40+256*i.val) 256 (by have := i.isLt;unfold WalkTransaction.stateWidth;omega)
  apply WalkTransaction.cache_eq_of_view
  simp only [SiteCache.physical_view,SiteCache.view,site,mask,slot]

theorem initial_context (tx : Host.Tx) (idx : UInt32) :
    let t := shape tx
    Context tx idx (cryptoInit (cacheRegion t) (curveRegion t) ((txRegion t).put (fun _ => false) (encode tx idx)))
      ({} : ReleaseMachine.State).cache (.named 1) := by
  let t := shape tx
  let w := cacheRegion t
  let c := curveRegion t
  let f := (txRegion t).put (fun _ => false) (encode tx idx)
  let base := WalkTransaction.cacheFrame w f
  let out := WalkCurve.initialFrame c base
  have disjoint := leftBeforeRight (total t*8) work
  have afterCache : before (txRegion t) w := outside_embedding _ _ _ disjoint
  have afterCurve : before (txRegion t) c := outside_embedding _ _ _ disjoint
  have cacheCurve : before w c := embedding_before _ _ _ (leftBeforeRight WalkTransaction.width WalkCurve.width)
  have unchanged : w.get out=w.get base := keep _ _ (outside_embedding c _ w cacheCurve) _ _
  refine ⟨(keep _ _ (outside_embedding c _ _ afterCurve) _ _).trans
    ((keep _ _ (outside_embedding w _ _ afterCache) _ _).trans (Layout.get_put ..)),?_,Layout.get_put ..⟩
  exact (sameCache w out base unchanged).trans (WalkTransaction.initial_cache w f)

end RegScript.NanoBase.RawSpend
