import RegScript.Nano.Control.LocatedValue

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch CandidateProbe TransactionFields ReleaseMachine OperandFrame

/-- The source and mounted state that enter the digest/write phase
after the flag and its charge have been consumed. -/
structure Ready (p : WalkPayload.Ports n m bs cs) (tx : RegScript.Host.Tx) (id : UInt32)
    (leaf : Bytes) (ann : Option Bytes) (r : Layout (total (shape tx)*8) m) (leafBits : Fin 32 → BytePins m)
    (a : Fin ((ann.map List.length).getD 0) → BytePins m) (w : Layout width m) (f : Frame m) (st : State) : Prop where
  encoded : r.get f=encode tx id
  digest : (List.ofFn leafBits).map (octet f)=leaf
  annex : (List.ofFn a).map (octet f)=ann.getD []
  store : StoreHolds (StoreFrame.store bs cs) (p.store.get f) st
  cache : st.cache=SiteCache.physical (site w) (mask w) (slot w) f

/-- The complete two-byte SIGHASH arm consumes the release flag,
charges the mounted fee, and agrees on rejection or the resulting
registers, banks and seven-slot cache. -/
theorem signature_step (p : WalkPayload.Ports n m bs cs) (short : 8≤bs) (tx : RegScript.Host.Tx) (id : UInt32)
    (active : id.toNat<(shape tx).inputs.length) (leaf : Bytes) (ann : Option Bytes) (r : Layout (total (shape tx)*8) m)
    (leafBits : Fin 32 → BytePins m) (a : Fin ((ann.map List.length).getD 0) → BytePins m) (w : Layout width m)
    (original : before r w) (leafSafe : ∀ i j,w.localPin (leafBits i j)=none) (annSafe : ∀ i j,w.localPin (a i j)=none)
    (away : before w p.store)
    (fallback : UInt8 → Nat → Nat → Plan m) (h : UInt8) (high : h.toNat/16=13) (pc : Nat) (f : Frame m)
    (host : ReleaseMachine.Host) (ord : Option Nat) (st : State) (flag : UInt8) (rest : Bytes) (head_ : st.code=flag::rest)
    (real : ∀ site flag,host.context.sighash site flag=RegScript.Host.sighash Hash.sha256 tx id leaf ann site flag)
    (paid : (run (p.fee 25) f).isSome=decide (25≤st.remaining))
    (ready : ∀ g,run (p.fee 25) f=some g →
      octet g (fun j => p.source.pin (p.code (pc+1) j))=flag ∧
        Ready p tx id leaf ann r leafBits a w g {st with code:=rest,remaining:=st.remaining-25}) :
    Option.Rel (fun g v =>
      StoreHolds (StoreFrame.store bs cs) (p.store.get g) v.2 ∧
      v.2.cache=SiteCache.physical (site w) (mask w) (slot w) g ∧
      ∃ charged,run (p.fee 25) f=some charged ∧ ExecMeter.ofState v.2=ExecMeter.ofState {st with remaining:=st.remaining-25} ∧
        ∀ j,w.localPin j=none → StoreFrame.unrelated ((StoreFrame.store bs cs).embed p.store) ⟨0,by omega⟩ j → g j=charged j)
      (run (lower (plan p w r leafBits a short fallback h pc 2)) f)
      (ReleaseMachine.sigHash true host ord pc (h.toNat%16) st) := by
  rw [correct,signature_gate _ _ _ _ _ _ _ _ _ _ high,source_opcode host ord pc _ st tx id leaf ann real,head_]
  let dst := h.toNat%16
  let charged := {st with code:=rest,remaining:=st.remaining-25}
  cases ran : run (p.fee 25) f with
  | none =>
    have bad : ¬25≤st.remaining := by simpa [ran] using paid.symm
    simp only [Option.bind_none,guard,bad,if_false];exact .none
  | some g =>
    have ok : 25≤st.remaining := by simpa [ran] using paid.symm
    obtain ⟨byte,inputs⟩ := ready g ran
    change octet g (code p (pc+1))=flag at byte
    simp only [Option.bind_some,byte,guard,ok,if_true,bind,pure]
    rw [typePlan_eq _ _ _ _ _ inputs.store]
    cases resolved : VM.hashType {registers := st.registers} flag with
    | none => exact .none
    | some t =>
      simp only [Option.bind_some]
      let pos := VM.codePosition pc flag
      let state := {charged with cache := CSource.Sighash.select st.cache pos.toUInt32}
      by_cases valid : (VM.CCrypto.sighashSlot t).toNat<7
      · rw [dif_pos valid]
        obtain ⟨mid,set,cache,kept⟩ := setPosition_eq w g pos
        rw [eval,eval,set,Option.bind_some]
        have unchanged {k} (l : Layout k m) (off : before l w) : l.get mid=l.get g :=
          funext fun j => kept _ (off j)
        have lanes {k} (b : Fin k → BytePins m) (safe : ∀ i j,w.localPin (b i j)=none) :
            (List.ofFn b).map (octet mid)=(List.ofFn b).map (octet g) := by
          rw [List.map_ofFn,List.map_ofFn]
          congr 1
          funext i
          simp only [Function.comp_apply,octet]
          rw [show (fun j => mid (b i j))=(fun j => g (b i j)) from funext fun j => kept _ (safe i j)]
        have readyStore : StoreHolds (StoreFrame.store bs cs) (p.store.get mid) state := by
          rw [unchanged _ (before_symm _ _ away)]
          exact cache_store _ _ _ _ inputs.store
        have readyCache : state.cache=cacheAt w mid := by
          rw [cache]
          exact congrArg (fun c => CSource.Sighash.select c pos.toUInt32) inputs.cache
        have step := fetch_write p short tx id active leaf ann t dst valid r leafBits a w mid state
          ((unchanged _ original).trans inputs.encoded) ((lanes _ leafSafe).trans inputs.digest)
          ((lanes _ annSafe).trans inputs.annex) original leafSafe annSafe away readyStore readyCache
        dsimp only at step
        cases result : writeResult tx id leaf ann t dst state with
        | none =>
          rw [result] at step
          rw [step];exact .none
        | some pair =>
          obtain ⟨outCache,next⟩ := pair
          rw [result] at step
          obtain ⟨out,ran_,store,view,keep⟩ := step
          rw [ran_];apply Option.Rel.some
          obtain ⟨cv,count⟩ := result_state _ _ _ _ _ _ _ _ _ result
          exact ⟨store,cache_eq_of_view (cv.trans view.symm),g,rfl,count,fun j away free => (keep j away free).trans (kept j away)⟩
      · rw [dif_neg valid]
        have miss : writeResult tx id leaf ann t dst state=none := by
          simp [writeResult,CSource.Sighash.lookup_eq,CSource.Sighash.cached,valid]
        change Option.Rel _ none ((writeResult tx id leaf ann t dst state).bind _)
        rw [miss];exact .none

end RegScript.NanoBase.WalkTransaction
