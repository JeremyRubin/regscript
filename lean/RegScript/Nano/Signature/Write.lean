import RegScript.Nano.Mounted.Cache

namespace RegScript.NanoBase.WalkTransaction
open OperandFrame CandidateProbe ControlBranch TransactionFields Native ReleaseMachine

private theorem cache_store (st : State) (c : CSource.Sighash.Cache) (s : MachineStore n bs cs)
    (f : Frame n) (ok : StoreHolds s f st) : StoreHolds s f {st with cache := c} :=
  ⟨ok.reg,ok.installed,ok.count,ok.capacity,ok.width,ok.variableWidth,ok.room,ok.occupied,ok.value⟩

/-- The imported C cache transition followed by its release destination
write, after flag decoding and the 25-unit debit have completed. -/
def writeResult (tx : RegScript.Host.Tx) (id : UInt32) (leaf : Bytes) (ann : Option Bytes)
    (flag : UInt8) (dst : Nat) (st : State) : Option (DigestCache × State) := do
  let (digest,cache) ← CSource.Sighash.lookup (provider tx id leaf ann) st.cache flag
  let (_,next) ← ReleaseMachine.write dst digest.val {st with cache}
  return (cache.view,next)

theorem fetch_write (p : WalkPayload.Ports n m bs cs) (short : 8≤bs) (tx : RegScript.Host.Tx) (id : UInt32)
    (active : id.toNat<(shape tx).inputs.length) (leaf : Bytes) (ann : Option Bytes) (flag : UInt8) (dst : Nat)
    (ok : (VM.CCrypto.sighashSlot flag).toNat<7) (r : Layout (total (shape tx)*8) m) (leafBits : Fin 32 → BytePins m)
    (a : Fin ((ann.map List.length).getD 0) → BytePins m) (w : Layout width m) (f : Frame m) (st : State)
    (encoded : r.get f=encode tx id) (leafOK : (List.ofFn leafBits).map (octet f)=leaf)
    (annOK : (List.ofFn a).map (octet f)=ann.getD []) (original : before r w)
    (leafSafe : ∀ i j,w.localPin (leafBits i j)=none) (annSafe : ∀ i j,w.localPin (a i j)=none)
    (away : before w p.store) (storeOK : StoreHolds (StoreFrame.store bs cs) (p.store.get f) st)
    (cacheOK : st.cache=SiteCache.physical (site w) (mask w) (slot w) f) :
    let cell : Fin 7 := ⟨_,ok⟩
    let step := (fetch (shape tx) (ann.map List.length) r leafBits a w flag cell).seq (emit p w short cell dst)
    match writeResult tx id leaf ann flag dst st with
    | none => eval step f=none
    | some (cache,next) => ∃ h,eval step f=some h ∧ StoreHolds (StoreFrame.store bs cs) (p.store.get h) next ∧
        SiteCache.view (site w) (mask w) (slot w) h=cache ∧
        ∀ j,w.localPin j=none → StoreFrame.unrelated ((StoreFrame.store bs cs).embed p.store) ⟨0,by omega⟩ j → h j=f j := by
  let cell : Fin 7 := ⟨_,ok⟩
  let read := fetch (shape tx) (ann.map List.length) r leafBits a w flag cell
  let view := SiteCache.view (site w) (mask w) (slot w)
  let cache := SiteCache.physical (site w) (mask w) (slot w) f
  have eqn := fetch_source tx id active leaf ann flag ok r leafBits a w f encoded leafOK annOK original leafSafe annSafe
  change (eval read f).map (fun g => ((view g).slots cell,view g))=
    (CSource.Sighash.lookup (provider tx id leaf ann) cache flag).map _ at eqn
  dsimp only
  rw [writeResult,cacheOK]
  cases got : CSource.Sighash.lookup (provider tx id leaf ann) cache flag with
  | none =>
    rw [got] at eqn
    cases ran : eval read f with
    | none => change (eval read f).bind _=none; rw [ran]; rfl
    | some g => rw [ran] at eqn; contradiction
  | some pair =>
    obtain ⟨d,c⟩ := pair
    rw [got] at eqn
    cases ran : eval read f with
    | none => rw [ran] at eqn; contradiction
    | some g =>
      rw [ran] at eqn
      obtain ⟨digest,cacheAfter⟩ := Prod.mk.inj (Option.some.inj eqn)
      have retained := fetch_outside tx id active _ r leafBits a w flag cell f g encoded original leafSafe annSafe ran
      have grid : p.store.get g=p.store.get f := funext fun i => retained _ (before_symm _ _ away i)
      have data := cache_store st c _ _ storeOK
      have writer := DigestOutput.plan_source p.store (slot w cell) (valueRow w) (by omega) dst g {st with cache:=c}
        (grid.symm ▸ data) (slot_row w cell) (row_before w _ away)
      have produced : SignatureStream.value g (SignatureStream.bytes (slot w cell))=d.val :=
        (SiteCache.slot_eq _ _ _ _ _).symm.trans digest
      dsimp only at writer
      rw [produced] at writer
      simp only [bind,Option.bind_some,pure]
      cases result : ReleaseMachine.write dst d.val {st with cache:=c} with
      | none =>
        rw [result] at writer
        change (eval read f).bind _=none; rw [ran,Option.bind_some]; exact writer
      | some pair =>
        obtain ⟨u,final⟩ := pair; cases u
        rw [result] at writer
        obtain ⟨h,written,rep,keep⟩ := writer
        have field {v : Nat} (l : Layout v m) (heap : before l (valueRow w)) (store : before l p.store) :
            l.get h=l.get g := funext fun i => keep _ (heap i) (WalkValue.outside_writer p.store (by omega) _ (store i))
        have same : view h=view g := by
          simp only [view,SiteCache.view,field _ (site_row w) (site_before w _ away),
            field _ (mask_row w) (mask_before w _ away),field _ (slot_row w _) (slot_before w _ away _)]
        refine ⟨h,?_,rep,same.trans cacheAfter,?_⟩
        · change (eval read f).bind _=some h; rw [ran,Option.bind_some]; exact written
        · intro j off other
          exact (keep j (off_row w j off) other).trans (retained j off)

end RegScript.NanoBase.WalkTransaction
