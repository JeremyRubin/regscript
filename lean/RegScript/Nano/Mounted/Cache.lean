import RegScript.Nano.Walk.Signature

namespace RegScript.NanoBase.WalkTransaction
open CandidateProbe TransactionFields SignatureTemplate ControlBranch OperandFrame Native

private theorem selected_input (tx : Host.Tx) (id : UInt32) (active : id.toNat<(shape tx).inputs.length)
    (r : Layout (total (shape tx)*8) m) (f : Frame m) (src : r.get f=encode tx id)
    (k : Fin (shape tx).inputs.length → Plan m) :
    eval (WalkValue.route r k (chosen (shape tx))) f=eval (k ⟨id.toNat,active⟩) f := by
  rw [WalkValue.route_eq,src]
  let got := number (encode tx id) (wordPin (shape tx) .selected)
  let bound := (shape tx).inputs.length
  let send := fun i => if h : i<bound then (Route.send ⟨i,h⟩ : Route (total (shape tx)*8) (Fin bound)) else .reject
  change ((if got<bound then (send got).eval (encode tx id) else none).bind _) = _
  have same : got=id.toNat := selected_value tx id
  rw [same,if_pos active]
  simp [send,bound,active,Route.eval]

/-- A fetch preserves every caller input and store pin outside the
signature workspace, including when it reads a previously cached slot. -/
theorem fetch_outside (tx : Host.Tx) (id : UInt32) (active : id.toNat<(shape tx).inputs.length)
    (ann : Option Nat) (raw : Layout (total (shape tx)*8) m) (leaf : Fin 32 → BytePins m)
    (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m) (flag : UInt8) (cell : Fin 7) (f g : Frame m)
    (source : raw.get f=encode tx id) (original : before raw w) (leafSafe : ∀ i j,w.localPin (leaf i j)=none)
    (annSafe : ∀ i j,w.localPin (a i j)=none)
    (ran : eval (fetch (shape tx) ann raw leaf a w flag cell) f=some g) :
    ∀ j,w.localPin j=none → g j=f j := by
  rw [fetch,SiteCache.fill_eq,selected_input tx id active raw f source] at ran
  split at ran
  · cases ran; simp
  · cases fresh : eval (freshDigest _ _ raw leaf a w ⟨id.toNat,active⟩ flag cell) f with
    | none => rw [fresh] at ran; contradiction
    | some out =>
      rw [fresh,Option.map_some] at ran; cases ran
      intro j outside
      have off : j≠SiteCache.flagPin (mask w) cell := by
        intro eq; have clear := off_mask w j outside; rw [eq] at clear; simp [SiteCache.flagPin,(mask w).read_pin] at clear
      change (if j=SiteCache.flagPin (mask w) cell then true else out j)=_
      rw [if_neg off]
      exact freshDigest_preserves _ _ raw leaf a w _ flag cell f out original leafSafe annSafe fresh j
        (off_slot w cell j outside) (off_sha w j outside) (fun i => off_temp w i j outside)

/-- The digest provider of the imported C cache reads the same full
transaction and returns a typed, 32-byte BIP341 digest. -/
def provider (tx : Host.Tx) (id : UInt32) (leaf : Bytes) (ann : Option Bytes) : CSource.Sighash.HostDigest :=
  fun site flag => (Host.sighash Hash.sha256 tx id leaf ann site.toNat flag).bind fun v =>
    if h : v.length=32 then some ⟨v,h⟩ else none

private theorem provider_eq (tx : Host.Tx) (id : UInt32) (active : id.toNat<(shape tx).inputs.length)
    (leaf : Bytes) (ann : Option Bytes) (site : UInt32) (flag : UInt8) :
    (provider tx id leaf ann site flag).map Subtype.val=Host.sighash Hash.sha256 tx id leaf ann site.toNat flag := by
  rw [provider,←make_eq tx id active leaf ann site flag]
  cases make (shape tx) ⟨id.toNat,active⟩ (ann.map List.length) flag <;> simp

/-- The real mounted hot/cold transaction arm refines the imported C
lookup, including its mask and all seven slots. All SHA passes use the
original transaction, authenticated leaf, optional annex and live site. -/
theorem fetch_source (tx : Host.Tx) (id : UInt32) (active : id.toNat<(shape tx).inputs.length)
    (leaf : Bytes) (ann : Option Bytes) (flag : UInt8) (ok : (VM.CCrypto.sighashSlot flag).toNat<7)
    (r : Layout (total (shape tx)*8) m) (leafBits : Fin 32 → BytePins m)
    (a : Fin ((ann.map List.length).getD 0) → BytePins m) (w : Layout width m) (f : Frame m)
    (src : r.get f=encode tx id)
    (leafOK : (List.ofFn leafBits).map (octet f)=leaf) (annOK : (List.ofFn a).map (octet f)=ann.getD [])
    (original : before r w) (leafSafe : ∀ i j,w.localPin (leafBits i j)=none) (annSafe : ∀ i j,w.localPin (a i j)=none) :
    let cell : Fin 7 := ⟨_,ok⟩
    let cache := SiteCache.view (site w) (mask w) (slot w)
    let c := SiteCache.physical (site w) (mask w) (slot w) f
    (eval (fetch (shape tx) (ann.map List.length) r leafBits a w flag cell) f).map (fun g => ((cache g).slots cell,cache g)) =
      (CSource.Sighash.lookup (provider tx id leaf ann) c flag).map (fun (d,v) => (d.val,v.view)) := by
  let host := provider tx id leaf ann
  let cell : Fin 7 := ⟨_,ok⟩
  let c := SiteCache.physical (site w) (mask w) (slot w) f
  let view := SiteCache.view (site w) (mask w) (slot w)
  let miss := freshDigest (shape tx) (ann.map List.length) r leafBits a w ⟨id.toNat,active⟩ flag cell
  change (eval (fetch _ _ r leafBits a w flag cell) f).map _=(CSource.Sighash.lookup host c flag).map _
  rw [fetch,SiteCache.fill_eq,selected_input tx id active r f src]
  cases hit : f (SiteCache.flagPin (mask w) cell) with
  | true =>
    have live := SiteCache.lookup_live (site w) (mask w) (slot w) f host flag ok hit
    rw [show CSource.Sighash.lookup host c flag=_ from live]
    rfl
  | false =>
    have cold := SiteCache.lookup_miss (site w) (mask w) (slot w) f host flag ok hit
    rw [show CSource.Sighash.lookup host c flag=_ from cold]
    have computed : (eval miss f).map (fun g => SignatureStream.value g (SignatureStream.bytes (slot w cell)))=
        (host c.site flag).map Subtype.val :=
      (freshDigest_eq tx id active leaf ann c.site flag cell r leafBits a w f src leafOK annOK (current_site r leafBits a w f)
        original leafSafe annSafe).trans (provider_eq tx id active leaf ann _ flag).symm
    change ((eval miss f).map (SiteCache.published (SiteCache.flagPin (mask w) cell))).map _=_
    cases ran : eval miss f with
    | none =>
      rw [ran] at computed
      cases provided : host c.site flag <;> simp_all
    | some g =>
      rw [ran] at computed
      cases provided : host c.site flag with
      | none => rw [provided] at computed; contradiction
      | some d =>
        rw [provided] at computed
        have prior {k : Nat} (l : Layout k m) (safe : retained w cell l) : l.get g=l.get f := by
          funext j
          exact freshDigest_preserves _ _ r leafBits a w _ flag cell f g original leafSafe annSafe ran
            (l.pin j) (safe.1 j) (safe.2.1 j) (fun i => safe.2.2 i j)
        have state := SiteCache.slot_written (site w) (mask w) (slot w) f g cell d.val
          (prior _ (site_retained w cell)) (prior _ (mask_retained w cell))
          (fun i off => prior _ (slot_retained w cell i (Ne.symm off))) (Option.some.inj computed)
        have published := SiteCache.publish_eq (site w) (mask w) (slot w) (site_mask w) (slot_mask w) g cell
        rw [state] at published
        simp only [Option.map_some]
        rw [published]
        simp [cell,CSource.Sighash.Cache.view]
        refine ⟨rfl,rfl,?_⟩; funext i
        split <;> rfl

end RegScript.NanoBase.WalkTransaction
