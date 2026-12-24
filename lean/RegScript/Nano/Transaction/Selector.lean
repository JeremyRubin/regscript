import RegScript.Nano.Transaction.Framed
import RegScript.Nano.Control.ConditionDecision

namespace RegScript.NanoBase.WalkTransaction
open ReleaseMachine VM CandidateProbe OperandFrame

/-- Timelocks preserve the cache and pay for the source read. -/
theorem selectorResult (s : State) (sel : UInt8) (mode : CTimelock.Mode)
    (host : ReleaseMachine.Host) (os : List Nat) (offset : Nat) (v : Unit × State)
    (banks cells : Nat) (short : 8≤banks) (frame : Frame (StoreFrame.size banks cells))
    (initial : WalkArithmetic.Ready banks cells frame s os.head?) (fit : StoreFrame.fits banks cells s)
    (bound : s.remaining<2^32)
    (ran : execute host os offset (lockHeader mode) {s with code:=[sel]}=some v) :
    v.2.code=[] ∧ v.2.remaining<2^32 ∧ StoreFrame.fits banks cells v.2 ∧ v.2.stream=s.stream ∧ v.2.curve=s.curve ∧
      v.2.cache=s.cache ∧ v.2.ages=s.ages := by
  let st := {s with code:=[]}
  have current : WalkArithmetic.Ready banks cells frame st os.head? :=
    ⟨ArithmeticCall.preservedStore initial.store st rfl rfl,initial.counters,initial.ordinal⟩
  rw [source_lock host os offset _ mode sel [] rfl] at ran
  obtain ⟨⟨x,t⟩,read,checked⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨fee,rfl⟩ := ConditionLoad.sourceFuel banks cells short frame st _ current sel x t read
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp checked
  exact ⟨rfl,by change s.remaining-fee<2^32;omega,fit,rfl,rfl,rfl,rfl⟩

theorem rowKeepsCache (w : Layout width m) (f g : Frame m)
    (keep : ∀ j,(valueRow w).localPin j=none → g j=f j) : cacheAt w g=cacheAt w f := by
  have same {k} (p : Layout k m) (off : before p (valueRow w)) : p.get g=p.get f := funext fun i => keep _ (off i)
  apply cache_eq_of_view
  simp only [cacheAt,SiteCache.physical_view,SiteCache.view,same _ (site_row w),same _ (mask_row w),fun i => same _ (slot_row w i)]

end RegScript.NanoBase.WalkTransaction
