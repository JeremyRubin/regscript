import RegScript.Nano.Transaction.ExplicitOpcode
import RegScript.Nano.Mounted.Timelock

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch CandidateProbe OperandFrame TransactionFields ReleaseMachine VM

set_option maxRecDepth 8192

private theorem source_state (p : Inputs m cells) (f : Frame m) (st : State) (ord : Option Nat)
    (holds : Holds p f st ord) (sel : UInt8) (v : Bytes) (next : State)
    (got : ReleaseMachine.source ord sel st=some (v,next)) :
    ∃ amount,next={st with remaining:=st.remaining-amount} := by
  rw [←selector_eq p f st ord holds sel] at got
  obtain ⟨q,_,charge⟩ := Option.bind_eq_some_iff.mp got
  simp only [charged,debit] at charge
  split at charge <;> try contradiction
  cases charge;exact ⟨_,rfl⟩

private theorem cacheSame (w : Layout width m) (f g : Frame m)
    (site_ : (site w).get g=(site w).get f) (mask_ : (mask w).get g=(mask w).get f)
    (slots : ∀ i,(slot w i).get g=(slot w i).get f) :
    SiteCache.physical (site w) (mask w) (slot w) g=SiteCache.physical (site w) (mask w) (slot w) f := by
  apply cache_eq_of_view;simp only [SiteCache.physical_view,SiteCache.view,site_,mask_,slots]

/-- The complete explicit-site opcode on the original public frame.
Every selector, including bank and ordinal addressing, pays the live
read cost before updating the site and the seven cached signatures. -/
theorem mounted_explicit (s : PresentedFrame.Shape) (cells extra : Nat)
    (work : Layout width (PresentedExecution.workspace extra)) {t : Shape} (raw : Layout (total t*8) (PresentedExecution.Machine s cells extra))
    {ann : Option Nat} (leaf : Fin 32 → BytePins (PresentedExecution.Machine s cells extra))
    (annex : Fin (ann.getD 0) → BytePins (PresentedExecution.Machine s cells extra)) (mainSize : Fin 32 → Fin (PresentedExecution.Machine s cells extra))
    (here : Nat → Layout 32 (PresentedExecution.Machine s cells extra) → Plan (PresentedExecution.Machine s cells extra))
    (fallback : UInt8 → Nat → Nat → Plan (PresentedExecution.Machine s cells extra)) (h : UInt8) (family : h.toNat/16=11)
    (tag : UInt8) (small : tag.toNat<254) (pc : Nat) (f : Frame (PresentedExecution.Machine s cells extra))
    (host : ReleaseMachine.Host) (ords : List Nat) (dst offset : Nat) (st : State) (rest : Bytes)
    (code_ : st.code=0x1b::tag::rest) (room : st.remaining<2^32) :
    let span := PresentedExecution.workspace extra
    let p := PresentedExecution.ports s cells extra
    let w := (PresentedWalk.extension s 64 cells span).inside work
    let cache := SiteCache.physical (site w) (mask w) (slot w)
    let lanes := PresentedWalk.counters s 64 cells span
    let charge := fun t : State => fun i : Fin 128 => (ExecMeter.encode (ExecMeter.ofState t)).getLsbD i.val
    octet f (code p (pc+1))=0x1b → octet f (code p (pc+2))=tag →
    StoreHolds (StoreFrame.store 64 cells) (p.store.get f) st → lanes.get f=charge st → cache f=st.cache →
    (if p.store.get f (StoreFrame.ordinalPresent 64 cells) then some (number (p.store.get f) (StoreFrame.ordinal 64 cells)) else none)=ords.head? →
    Option.Rel (fun g (v : Unit × State) =>
      StoreHolds (StoreFrame.store 64 cells) (p.store.get g) v.2 ∧ lanes.get g=charge v.2 ∧ cache g=v.2.cache ∧
      ∃ bill,MeterViews.Stable s 64 cells span f bill ∧ ∀ j,w.localPin j=none → g j=bill j)
      (run (lower (plan p w raw leaf annex (by decide) mainSize here fallback h pc 3)) f)
      (sourcePolicy host ords offset dst st) := by
  dsimp only
  intro cmd tag_ rep counts cached ord
  let span := PresentedExecution.workspace extra
  let p := PresentedExecution.ports s cells extra
  let ext := PresentedWalk.extension s 64 cells span
  let w := ext.inside work
  let row := valueRow w
  let cache := SiteCache.physical (site w) (mask w) (slot w)
  let st' := {st with code:=rest}
  have away : before w p.store := fun i => PresentedWalk.extension_store s 64 cells span (work.pin i)
  have free := before_symm _ _ (row_before w _ away)
  have holds := ArithmeticCall.preservedStore rep st' rfl rfl
  have read := WalkValue.metered_source s 64 cells span (by decide) row f st' tag ords.head? free holds ord counts room
  rw [correct,explicit_gate p w raw leaf annex (by decide) mainSize here fallback h pc f family tag small cmd tag_,source_explicit host ords offset dst st tag small rest code_,WalkValue.source_bind]
  let reader := WalkValue.source p.store row (by decide) p.fee tag.toNat (.action .skip)
  change Option.Rel _ ((eval reader f).bind _) ((ReleaseMachine.source ords.head? tag st').bind _)
  dsimp only at read
  erw [←WalkValue.source_fee s 64 cells span p.store row (by decide) tag.toNat (.action .skip) f] at read
  change Option.Rel _ (eval reader f) (ReleaseMachine.source ords.head? tag st') at read
  cases got : ReleaseMachine.source ords.head? tag st' with
  | none =>
    rw [got] at read
    cases selected : eval reader f with
    | none => exact .none
    | some a => rw [selected] at read;cases read
  | some arg =>
    obtain ⟨xs,t⟩ := arg
    have changed := source_state (ArithmeticCall.args 64 cells (by decide)).left (p.store.get f) st' ords.head?
      (holds.reader _ (by decide) _ _ _ _ ord) tag xs t got
    obtain ⟨cost,rfl⟩ := changed
    rw [got] at read
    cases captured : eval reader f with
    | none => rw [captured] at read;cases read
    | some z =>
      rw [captured] at read
      cases read with
      | some info =>
        obtain ⟨bytes,store,meter,bill,stable,preserve⟩ := info
        have grid (k) (l : Layout k (PresentedExecution.workspace extra)) (off : before (ext.inside l) row) :
            (ext.inside l).get z=(ext.inside l).get f := by
          have clean : (ext.inside l).get z=(ext.inside l).get bill := funext fun i => preserve _ (off i)
          rw [clean,Layout.inside_get,Layout.inside_get,MeterViews.external stable]
        have original : cache z=st.cache := (cacheSame w f z (grid _ (site work) (site_row w))
          (grid _ (mask work) (mask_row w)) (fun i => grid _ (slot work i) (slot_row w i))).trans cached
        have step := explicit_value w z
        change (if (valueOf row z).length≤4 then _ else _) at step
        by_cases fit : xs.length≤4
        · have nice : (valueOf row z).length≤4 := bytes ▸ fit
          rw [if_pos nice] at step
          obtain ⟨final,ran_,out,keep⟩ := step
          change Option.Rel _ (eval (explicitValue w) z) (if xs.length≤4 then some _ else none)
          rw [ran_,if_pos fit];apply Option.Rel.some
          have unchanged : p.store.get final=p.store.get z := funext fun i => keep _ (before_symm _ _ away i)
          have ledger {k : Nat} (l : Layout k (StoreFrame.size 64 cells)) : l.get (p.store.get final)=l.get (p.store.get z) := congrArg l.get unchanged
          refine ⟨?_,?_,?_,bill,stable,?_⟩
          · rw [unchanged];exact ArithmeticCall.preservedStore store _ rfl rfl
          · simp only [PresentedWalk.counters,Layout.inside_get] at meter ⊢
            exact (ledger (StoreFrame.counters 64 cells)).trans meter
          · change cache final=_
            change cache final=CSource.Sighash.select (cache z) (unsigned (valueOf row z)).toUInt32 at out
            rw [out,original,bytes]
          · intro j away_;exact (keep j away_).trans (preserve j (off_row w _ away_))
        · have bad : ¬(valueOf row z).length≤4 := bytes ▸ fit
          rw [if_neg bad] at step
          change Option.Rel _ (eval (explicitValue w) z) (if xs.length≤4 then some _ else none)
          rw [step,if_neg fit];exact .none

end RegScript.NanoBase.WalkTransaction
