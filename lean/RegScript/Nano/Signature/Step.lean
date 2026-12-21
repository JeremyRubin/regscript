import RegScript.Nano.Signature.State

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
    (away : before w p.store) (mainSize : Fin 32 → Fin m) (here : Nat → Layout 32 m → Plan m)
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
      (run (lower (plan p w r leafBits a short mainSize here fallback h pc 2)) f)
      (ReleaseMachine.sigHash true host ord (h.toNat%16) st) := by
  rw [correct,signature_gate _ _ _ _ _ _ _ _ _ _ _ _ high,source_opcode host ord _ st tx id leaf ann real,head_]
  let dst := h.toNat%16
  let state := {st with code:=rest,remaining:=st.remaining-25}
  cases ran : run (p.fee 25) f with
  | none =>
    have bad : ¬25≤st.remaining := by simpa [ran] using paid.symm
    simp only [Option.bind_none,guard,bad,if_false];exact .none
  | some g =>
    have ok : 25≤st.remaining := by simpa [ran] using paid.symm
    obtain ⟨byte,inputs⟩ := ready g ran
    simp only [Option.bind_some,byte,guard,ok,if_true,bind,pure]
    by_cases valid : (VM.CCrypto.sighashSlot flag).toNat<7
    · rw [dif_pos valid]
      have step := fetch_write p short tx id active leaf ann flag dst valid r leafBits a w g state
        inputs.encoded inputs.digest inputs.annex original leafSafe annSafe away inputs.store inputs.cache
      dsimp only at step
      cases result : writeResult tx id leaf ann flag dst state with
      | none =>
        rw [result] at step
        rw [step];exact .none
      | some pair =>
        obtain ⟨cache,t⟩ := pair
        rw [result] at step
        obtain ⟨out,ran_,store,view,keep⟩ := step
        rw [ran_];apply Option.Rel.some
        obtain ⟨cv,count⟩ := result_state _ _ _ _ _ _ _ _ _ result
        exact ⟨store,cache_eq_of_view (cv.trans view.symm),g,rfl,count,keep⟩
    · rw [dif_neg valid]
      have miss : writeResult tx id leaf ann flag dst state=none := by
        simp [writeResult,CSource.Sighash.lookup_eq,CSource.Sighash.cached,valid]
      change Option.Rel _ none ((writeResult tx id leaf ann flag dst state).bind _)
      rw [miss];exact .none

end RegScript.NanoBase.WalkTransaction
