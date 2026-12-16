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

end RegScript.NanoBase.RawSpend
