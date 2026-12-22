import RegScript.Nano.Signature.State

namespace RegScript.NanoBase.WalkTransaction
open VM ReleaseMachine ControlBranch CandidateProbe OperandFrame

attribute [local irreducible] site mask slot nextSite change

abbrev cacheAt (w : Layout width m) := SiteCache.physical (site w) (mask w) (slot w)

theorem changeSelected (w : Layout width m) (f : Frame m) (v : Nat)
    (next : (nextSite w).get f=positionBits v) :
    ∃ g,run (change w) f=some g ∧ cacheAt w g=CSource.Sighash.select (cacheAt w f) v.toUInt32 ∧
      ∀ j,w.localPin j=none → g j=f j := by
  obtain ⟨g,done_⟩ : ∃ g,run (change w) f=some g := ⟨_,change_eq ..⟩
  have observed := change_source w f
  rw [done_,Option.map_some,Option.some.injEq] at observed
  change (cacheAt w g).view=(CSource.Sighash.select (cacheAt w f) ⟨bits ((nextSite w).get f)⟩).view at observed
  have num : bits (positionBits v)=BitVec.ofNat 32 v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bits_at _ ⟨i,hi⟩,BitVec.getLsbD_ofNat];simp [positionBits,hi]
  rw [next,num] at observed
  refine ⟨g,done_,cache_eq_of_view observed,?_⟩
  intro j off
  rw [change_eq,Option.some.injEq] at done_
  rw [←done_]
  simp only [Layout.put,off_site w j off]
  split <;> simp [Layout.put,off_mask w j off]

theorem setPosition_eq (w : Layout width m) (f : Frame m) (v : Nat) :
    ∃ g,run (setPosition w v) f=some g ∧ cacheAt w g=CSource.Sighash.select (cacheAt w f) v.toUInt32 ∧
      ∀ j,w.localPin j=none → g j=f j := by
  let t := (nextSite w).put f (positionBits v)
  have stable {k} (l : Layout k m) (sep : before l (nextSite w)) : l.get t = l.get f := by
    funext j; simp [t,Layout.get,Layout.put,sep j]
  have same : cacheAt w t = cacheAt w f := by
    apply cache_eq_of_view
    simp only [cacheAt,SiteCache.physical_view,SiteCache.view,stable _ (site_next w),
      stable _ (mask_next w),fun i => stable _ (slot_next w i)]
  obtain ⟨g,ran,sel,other⟩ := changeSelected w t v (Layout.get_put ..)
  rw [same] at sel
  refine ⟨g,?_,sel,?_⟩
  · rw [setPosition,run,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some]
    exact ran
  · intro j off
    rw [other j off];simp [t,Layout.put,off_next w j off]

end RegScript.NanoBase.WalkTransaction
