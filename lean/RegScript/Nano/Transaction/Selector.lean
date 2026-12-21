import RegScript.Nano.Transaction.Framed
import RegScript.Nano.Control.ConditionDecision

namespace RegScript.NanoBase.WalkTransaction
open ReleaseMachine VM CandidateProbe OperandFrame

def selectorKind (m : Option CTimelock.Mode) : UInt8 := m.elim 0x1b CTimelock.Mode.op

/-- Operand selection changes only the source-dependent fee. The
explicit site additionally selects a cache. Every timelock preserves it. -/
theorem selectorResult (s : State) (sel : UInt8) (m : Option CTimelock.Mode) (explicit : m=none → sel.toNat<254)
    (host : ReleaseMachine.Host) (os : List Nat) (offset dst : Nat) (v : Unit × State)
    (banks cells : Nat) (short : 8≤banks) (frame : Frame (StoreFrame.size banks cells))
    (initial : WalkArithmetic.Ready banks cells frame s os.head?) (fit : StoreFrame.fits banks cells s)
    (bound : s.remaining<2^32)
    (ran : sourcePolicy host os offset dst {s with code:=[selectorKind m,sel]}=some v) :
    v.2.code=[] ∧ v.2.remaining<2^32 ∧ StoreFrame.fits banks cells v.2 ∧ v.2.stream=s.stream ∧ v.2.curve=s.curve ∧
      (m.isSome=true → v.2.cache=s.cache) := by
  let st := {s with code:=[]}
  have current : WalkArithmetic.Ready banks cells frame st os.head? :=
    ⟨ArithmeticCall.preservedStore initial.store st rfl rfl,initial.counters,initial.ordinal⟩
  cases m with
  | none =>
    rw [source_explicit host os offset dst _ sel (explicit rfl) [] rfl] at ran
    obtain ⟨⟨x,t⟩,read,wrote⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨fee,rfl⟩ := ConditionLoad.sourceFuel banks cells short frame st _ current sel x t read
    split at wrote <;> try contradiction
    cases wrote
    exact ⟨rfl,by change s.remaining-fee<2^32;omega,fit,rfl,rfl,by intro bad;contradiction⟩
  | some mode =>
    rw [source_lock host os offset dst _ mode sel [] rfl] at ran
    obtain ⟨⟨x,t⟩,read,checked⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨fee,rfl⟩ := ConditionLoad.sourceFuel banks cells short frame st _ current sel x t read
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp checked
    exact ⟨rfl,by change s.remaining-fee<2^32;omega,fit,rfl,rfl,fun _ => rfl⟩

theorem rowKeepsCache (w : Layout width m) (f g : Frame m)
    (keep : ∀ j,(valueRow w).localPin j=none → g j=f j) : cacheAt w g=cacheAt w f := by
  have same {k} (p : Layout k m) (off : before p (valueRow w)) : p.get g=p.get f := funext fun i => keep _ (off i)
  apply cache_eq_of_view
  simp only [cacheAt,SiteCache.physical_view,SiteCache.view,same _ (site_row w),same _ (mask_row w),fun i => same _ (slot_row w i)]

end RegScript.NanoBase.WalkTransaction
