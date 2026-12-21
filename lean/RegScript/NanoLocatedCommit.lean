import RegScript.Nano.Control.LocatedValue

namespace RegScript.NanoBase.WalkTransaction
open VM ReleaseMachine ControlBranch CandidateProbe OperandFrame

private theorem afterNext {k m} (w : Layout width m) (f : Frame m) (v : Nat) (l : Layout k m)
    (off : before l (nextSite w)) : l.get ((nextSite w).put f (WalkSite.siteBits v))=l.get f := by
  funext i;simp only [Layout.get,Layout.put,off i]

/-- Compose the bounded locator, reserved sentinel check, optional
register write and cache selection on the original caller frame. -/
theorem commitSite (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (dst : Option (Fin 15))
    (f : Frame m) (st : State) (op : Plan m) (siteId : Option Nat)
    (haveStore : StoreHolds (StoreFrame.store bs cs) (p.store.get f) st) (off : before w p.store)
    (cached : cacheAt w f=st.cache)
    (located : eval op f=siteId.bind fun v => if v<2^32 then some ((nextSite w).put f (WalkSite.siteBits v)) else none) :
    Option.Rel (fun g t => StoreHolds (StoreFrame.store bs cs) (p.store.get g) t ∧ cacheAt w g=t.cache ∧
      ∀ j,w.localPin j=none → awayRegister p dst j → g j=f j)
      ((eval op f).bind (eval (locatedTail p w short dst)))
      (siteId.bind fun v => if v<0xffffffff then some (locatedState dst v st) else none) := by
  rw [located]
  cases siteId with
  | none => exact .none
  | some v =>
    simp only [Option.bind_some]
    by_cases fits : v<2^32
    · rw [if_pos fits,Option.bind_some]
      let z := (nextSite w).put f (WalkSite.siteBits v)
      have outside (j) (sep : w.localPin j=none) : z j=f j := by simp only [z,Layout.put,off_next w j sep]
      have saved : p.store.get z=p.store.get f := funext fun i => outside _ (before_symm _ _ off i)
      have c : cacheAt w z=cacheAt w f := by
        apply cache_eq_of_view
        simp only [cacheAt,SiteCache.physical_view,SiteCache.view,z,afterNext w f v _ (site_next w),
          afterNext w f v _ (mask_next w),fun i => afterNext w f v _ (slot_next w i)]
      have step := located_value p w short dst v z st (saved ▸ haveStore) (Layout.get_put ..) off (c.trans cached) fits
      by_cases valid : v<0xffffffff
      · rw [if_pos valid] at step ⊢
        obtain ⟨g,ran,store,cache,keep⟩ := step
        rw [ran]
        exact .some ⟨store,cache,fun j sep away => (keep j sep away).trans (outside j sep)⟩
      · rw [if_neg valid] at step ⊢
        rw [step];exact .none
    · rw [if_neg fits,if_neg (by omega : ¬v<0xffffffff)];exact .none

end RegScript.NanoBase.WalkTransaction
