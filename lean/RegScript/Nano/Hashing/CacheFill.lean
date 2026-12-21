import RegScript.Nano.Hashing.CacheChange

namespace RegScript.NanoBase.SiteCache
open CandidateProbe Native ControlBranch

def flagPin (mask : Layout 8 m) (i : Fin 7) := mask.pin ⟨i.val,by have := i.isLt; omega⟩

/-- Only publish the validity bit after a successful installation of all
32 digest bytes. A live flag leaves every pin of the frame untouched. -/
def fill (mask : Layout 8 m) (i : Fin 7) (miss : Plan m) : Plan m :=
  let p := flagPin mask i
  .branch p (.action .skip) (miss.seq (.action (.literal p true)))

theorem fill_eq (mask : Layout 8 m) (i : Fin 7) (miss : Plan m) (f : Frame m) :
    eval (fill mask i miss) f=if f (flagPin mask i) then some f
      else (eval miss f).map (fun g j => if j=flagPin mask i then true else g j) := by
  cases b : f (flagPin mask i) <;> cases h : eval miss f <;> simp [fill,eval,run,b,h]

private theorem bit_mask (mask : Layout 8 m) (f : Frame m) (i : Fin 7) :
    ((⟨bits (mask.get f)⟩ : UInt8) &&& (1 <<< i.val.toUInt8) != 0)=f (flagPin mask i) := by
  have encoded := bits_at (mask.get f) (⟨i.val,by have h := i.isLt; omega⟩ : Fin 8)
  let num : UInt8 := ⟨bits (mask.get f)⟩
  have test : ∀ a : Fin 256, ∀ b : Fin 7, (a.val.toUInt8 &&& (1 <<< b.val.toUInt8) != 0)=a.val.toUInt8.toBitVec.getLsbD b.val := by decide +kernel
  have ok := test ⟨num.toNat,num.toNat_lt⟩ i
  simpa [num] using ok.trans (by simpa [num,flagPin,Layout.get] using encoded)

theorem lookup_live (site : Layout 32 m) (mask : Layout 8 m) (slot : Fin 7 → Layout 256 m) (f : Frame m)
    (host : CSource.Sighash.HostDigest) (flag : UInt8) (ok : (VM.CCrypto.sighashSlot flag).toNat<7)
    (hit : f (flagPin mask ⟨_,ok⟩)=true) :
    let c := physical site mask slot f
    CSource.Sighash.lookup host c flag=some (c.slots ⟨_,ok⟩,c) := by
  let i : Fin 7 := ⟨(VM.CCrypto.sighashSlot flag).toNat,ok⟩
  have flagset := bit_mask mask f i
  have present : ((physical site mask slot f).mask &&& (1 <<< VM.CCrypto.sighashSlot flag) != 0)=true := by
    simpa [physical,i,hit] using flagset
  simp [CSource.Sighash.lookup_eq,CSource.Sighash.cached,ok,present]


theorem lookup_miss (site : Layout 32 m) (mask : Layout 8 m) (slot : Fin 7 → Layout 256 m) (f : Frame m)
    (host : CSource.Sighash.HostDigest) (flag : UInt8) (ok : (VM.CCrypto.sighashSlot flag).toNat<7)
    (absent : f (flagPin mask ⟨_,ok⟩)=false) :
    let c := physical site mask slot f
    CSource.Sighash.lookup host c flag=(host c.site flag).map (fun d => (d,{c with
      mask := c.mask ||| (1 <<< VM.CCrypto.sighashSlot flag),
      slots := fun i => if i.val=(VM.CCrypto.sighashSlot flag).toNat then d else c.slots i})) := by
  let i : Fin 7 := ⟨(VM.CCrypto.sighashSlot flag).toNat,ok⟩
  have clear : ((physical site mask slot f).mask &&& (1 <<< VM.CCrypto.sighashSlot flag) != 0)=false := by
    simpa [physical,i,absent] using bit_mask mask f i
  simp [CSource.Sighash.lookup_eq,CSource.Sighash.cached,ok,clear]
  cases host (physical site mask slot f).site flag <;> rfl

def published (p : Fin m) (f : Frame m) : Frame m := fun j => if j=p then true else f j

private theorem mask_set (mask : Layout 8 m) (f : Frame m) (i : Fin 7) :
    (⟨bits (mask.get (published (flagPin mask i) f))⟩ : UInt8) =
      (⟨bits (mask.get f)⟩ : UInt8) ||| (1 <<< i.val.toUInt8) := by
  let x : UInt8 := ⟨bits (mask.get f)⟩
  have table : ∀ a : Fin 256, ∀ b : Fin 7, ∀ c : Fin 8,
      (a.val.toUInt8 ||| (1 <<< b.val.toUInt8)).toBitVec.getLsbD c.val=
        (if c.val=b.val then true else a.val.toUInt8.toBitVec.getLsbD c.val) := by decide +kernel
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  let ix : Fin 8 := ⟨j,h⟩
  have expected := table ⟨x.toNat,x.toNat_lt⟩ i ix
  change (bits _).getLsbD j=(x ||| (1 <<< i.val.toUInt8)).toBitVec.getLsbD j
  rw [bits_at _ ix]
  have same : mask.pin ix=flagPin mask i ↔ j=i.val := by
    constructor
    · intro eq; have e := congrArg mask.localPin eq; simpa [flagPin,mask.read_pin,Fin.ext_iff,ix] using e
    · intro e; apply congrArg mask.pin; exact Fin.ext e
  simp [Layout.get,published,same,ix,x] at expected ⊢
  exact (congrArg (fun b => decide (j=i.val) || b) (bits_at (mask.get f) ix).symm).trans expected.symm

/-- Publishing a completed digest sets one flag and preserves the full
site and each of the seven 32-byte slot observations. -/
theorem publish_eq (site : Layout 32 m) (mask : Layout 8 m) (slots : Fin 7 → Layout 256 m)
    (ap : OperandFrame.before site mask) (safe : ∀ i,OperandFrame.before (slots i) mask)
    (f : Frame m) (i : Fin 7) :
    view site mask slots (published (flagPin mask i) f) =
      { view site mask slots f with mask := (view site mask slots f).mask ||| (1 <<< i.val.toUInt8) } := by
  have preserved {w : Nat} (l : Layout w m) (apart : OperandFrame.before l mask) :
      l.get (published (flagPin mask i) f)=l.get f := by
    funext j; have unequal : l.pin j≠flagPin mask i := by
      intro eq; have h := apart j; rw [eq] at h; simp [flagPin,mask.read_pin] at h
    simp [Layout.get,published,unequal]
  simp only [view,preserved _ ap,preserved _ (safe _),mask_set]
/-- Observe the host digest write before setting its flag. Other live
and inactive slots carry their previous bytes. -/
theorem slot_written (site : Layout 32 m) (mask : Layout 8 m) (slots : Fin 7 → Layout 256 m)
    (f g : Frame m) (cell : Fin 7) (bytes : Bytes)
    (sameSite : site.get g=site.get f) (sameMask : mask.get g=mask.get f)
    (other : ∀ i,i≠cell → (slots i).get g=(slots i).get f)
    (made : SignatureStream.value g (SignatureStream.bytes (slots cell))=bytes) :
    view site mask slots g={view site mask slots f with slots :=
      fun i => if i.val=cell.val then bytes else (view site mask slots f).slots i} := by
  have slotsEq : (view site mask slots g).slots=
      fun i => if i.val=cell.val then bytes else (view site mask slots f).slots i := by
    funext i; by_cases same : i=cell
    · subst i; simp [slot_eq,made]
    · have ne : i.val≠cell.val := fun e => same (Fin.ext e)
      simp only [if_neg ne,view,other i same]
  change Native.DigestCache.mk _ _ (view site mask slots g).slots=_
  rw [slotsEq]
  simp [view,sameSite,sameMask]

end RegScript.NanoBase.SiteCache
