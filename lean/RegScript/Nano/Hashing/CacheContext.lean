import RegScript.Nano.Transaction.Context
import RegScript.Nano.Control.LocatedValue

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open OperandFrame TransactionFields WalkTransaction

private abbrev work := WalkTransaction.width+WalkCurve.width

/-- Updating the site's seven cache entries preserves the transaction
and both named and explicit curves when their physical regions agree. -/
theorem contextWithCache (tx : Host.Tx) (idx : UInt32) (f g : Frame (storage (shape tx) work))
    (old new : CSource.Sighash.Cache) (domain : VM.Domain) (h : Context tx idx f old domain)
    (txSame : (txRegion (shape tx)).get g=(txRegion (shape tx)).get f)
    (curves : (curveRegion (shape tx)).get g=(curveRegion (shape tx)).get f)
    (updated : cacheAt (cacheRegion (shape tx)) g=new) : Context tx idx g new domain := by
  let c := curveRegion (shape tx)
  have mode : (WalkCurve.mode c).get g=(WalkCurve.mode c).get f := by
    simp only [WalkCurve.mode,Layout.inside_get,curves,c]
  have params : (WalkCurve.parameters c).get g=(WalkCurve.parameters c).get f := by
    simp only [WalkCurve.parameters,Layout.inside_get,curves,c]
  refine ⟨txSame.trans h.1,updated,?_⟩
  cases domain with
  | named id => exact mode.trans h.2.2
  | explicit width fields =>
    obtain ⟨fit,pos,flags,data⟩ := h.2.2
    refine ⟨fit,pos,mode.trans flags,?_⟩
    rw [data];apply congrArg List.ofFn;funext k
    apply UInt8.toBitVec_inj.mp
    apply congrArg CandidateProbe.bits;funext bit
    exact (congrFun params ⟨8*k.val+bit.val,by have := k.isLt;have := bit.isLt;omega⟩).symm

theorem txBeforeCache (t : TransactionFields.Shape) : before (txRegion t) (cacheRegion t) :=
  outside_embedding _ _ _ (leftBeforeRight _ _)

theorem curveBeforeCache (t : TransactionFields.Shape) : before (curveRegion t) (cacheRegion t) :=
  embedding_before _ _ _ (before_symm _ _ (leftBeforeRight _ _))

theorem embeddedCache (w : Layout WalkTransaction.width n) (outer : Layout n m) (f : Frame m) :
    cacheAt (outer.inside w) f=cacheAt w (outer.get f) := by
  apply cache_eq_of_view
  rfl

end RegScript.NanoBase.RawSpend
