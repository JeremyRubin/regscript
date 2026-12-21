import RegScript.Nano.Control.LocatedOpcode

namespace RegScript.NanoBase.WalkTransaction
open VM ReleaseMachine ControlBranch CandidateProbe OperandFrame

abbrev cacheAt (w : Layout width m) := SiteCache.physical (site w) (mask w) (slot w)

def awayRegister (p : WalkPayload.Ports n m bs cs) (dst : Option (Fin 15)) (j : Fin m) :=
  ∀ i,dst=some i → (p.store.inside ((StoreFrame.store bs cs).register i)).localPin j=none

private theorem changeSelected (w : Layout width m) (f : Frame m) (v : Nat)
    (next : (nextSite w).get f=WalkSite.siteBits v) :
    ∃ g,run (change w) f=some g ∧ cacheAt w g=CSource.Sighash.select (cacheAt w f) v.toUInt32 ∧
      ∀ j,w.localPin j=none → g j=f j := by
  obtain ⟨g,done_⟩ : ∃ g,run (change w) f=some g := ⟨_,change_eq ..⟩
  have observed := change_source w f
  rw [done_,Option.map_some,Option.some.injEq] at observed
  change (cacheAt w g).view=(CSource.Sighash.select (cacheAt w f) ⟨bits ((nextSite w).get f)⟩).view at observed
  have num : bits (WalkSite.siteBits v)=BitVec.ofNat 32 v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bits_at _ ⟨i,hi⟩,BitVec.getLsbD_ofNat];simp [WalkSite.siteBits,hi]
  rw [next,num] at observed
  refine ⟨g,done_,cache_eq_of_view observed,?_⟩
  intro j off
  rw [change_eq,Option.some.injEq] at done_
  rw [←done_]
  simp only [Layout.put,off_site w j off]
  split <;> simp [Layout.put,off_mask w j off]

private def storeSelected (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) :
    Option (Fin 15) → Plan m
  | none => .action .skip
  | some i => storeSite p w short i.val

private theorem keepSaved (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs)
    (dst : Option (Fin 15)) (value : Nat) (f : Frame m) (st : State)
    (haveStore : StoreHolds (StoreFrame.store bs cs) (p.store.get f) st)
    (initial : (nextSite w).get f=WalkSite.siteBits value) (off : before w p.store) :
    ∃ g,eval (storeSelected p w short dst) f=some g ∧
      StoreHolds (StoreFrame.store bs cs) (p.store.get g) (locatedState dst value st) ∧
      (nextSite w).get g=WalkSite.siteBits value ∧ cacheAt w g=cacheAt w f ∧
      ∀ j,w.localPin j=none → awayRegister p dst j → g j=f j := by
  cases dst with
  | none => exact ⟨f,rfl,ArithmeticCall.preservedStore haveStore _ rfl rfl,initial,rfl,fun _ _ _ => rfl⟩
  | some dst =>
    obtain ⟨g,t,ran,wrote,next,keep⟩ := storeSite_eq p w short dst value f st haveStore initial (row_before w _ off)
    rw [nativeReg _ _ _ (by have := dst.isLt;omega),if_pos ⟨dst.isLt,by simp⟩,Option.some.injEq] at wrote
    cases wrote
    have reg := outside_embedding p.store ((StoreFrame.store bs cs).register dst) w off
    let r := valueRow w
    have lane {k : Nat} (port : Layout k m) (loc : ∀ i,∃ j,w.pin j=port.pin i) (safe : before port r) :
        port.get g=port.get f := by
      funext i;apply keep _ (safe i);obtain ⟨j,found⟩ := loc i;rw [←found];exact reg j
    have n := lane (nextSite w) (fun _ => ⟨_,rfl⟩) (before_symm _ _ (row_next w))
    have s := lane (site w) (fun _ => ⟨_,rfl⟩) (site_row w)
    have b := lane (mask w) (fun _ => ⟨_,rfl⟩) (mask_row w)
    have l := fun i => lane (slot w i) (fun _ => ⟨_,rfl⟩) (slot_row w i)
    have cache : cacheAt w g=cacheAt w f := by
      apply cache_eq_of_view;simp only [cacheAt,SiteCache.physical_view,SiteCache.view,s,b,l]
    exact ⟨g,ran,ArithmeticCall.preservedStore next _ rfl rfl,n.trans initial,cache,
      fun j h away => keep j (off_row w j h) (away dst rfl)⟩

/-- After the locator, both signature-site modes check the reserved
sentinel, optionally publish four bytes, then select the new cache site.
The result includes every operand and all seven cached signature modes. -/
theorem located_value (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs)
    (dst : Option (Fin 15)) (value : Nat) (f : Frame m) (st : State)
    (haveStore : StoreHolds (StoreFrame.store bs cs) (p.store.get f) st)
    (initial : (nextSite w).get f=WalkSite.siteBits value) (off : before w p.store)
    (cached : cacheAt w f=st.cache) (fits : value<2^32) :
    if value<0xffffffff then ∃ g,eval (locatedTail p w short dst) f=some g ∧
      StoreHolds (StoreFrame.store bs cs) (p.store.get g) (locatedState dst value st) ∧
      cacheAt w g=(locatedState dst value st).cache ∧ ∀ j,w.localPin j=none → awayRegister p dst j → g j=f j
    else eval (locatedTail p w short dst) f=none := by
  have allowed := permittedSite_eq w f value fits initial
  by_cases permitted : value<0xffffffff
  · rw [if_pos permitted]
    obtain ⟨g,step,values,chosen,cache,keep⟩ := keepSaved p w short dst value f st haveStore initial off
    obtain ⟨z,changed,selected,room⟩ := changeSelected w g value chosen
    have store : p.store.get z=p.store.get g := funext fun j => room _ (before_symm _ _ off j)
    refine ⟨z,?_,store ▸ values,?_,fun j off_ away => (room _ off_).trans (keep j off_ away)⟩
    · change (run (permittedSite w) f).bind (fun t => (eval (storeSelected p w short dst) t).bind (run (change w)))=_
      rw [allowed,if_pos permitted,Option.bind_some,step,Option.bind_some,changed]
    · rw [selected,cache,cached];rfl
  · rw [if_neg permitted]
    change (run (permittedSite w) f).bind _=none;rw [allowed,if_neg permitted];rfl

end RegScript.NanoBase.WalkTransaction
