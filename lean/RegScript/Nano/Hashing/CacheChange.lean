import RegScript.Nano.Site.Cache
import RegScript.Nano.Signature.StreamProof
import RegScript.CSource.Value.Cache

namespace RegScript.NanoBase.SiteCache
open CandidateProbe OperandFrame SignatureStream Native

private def digest (v : Frame 256) : Bytes := List.ofFn fun i : Fin 32 =>
  octet v fun j => ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

def view (site : Layout 32 m) (mask : Layout 8 m) (slots : Fin 7 → Layout 256 m) (f : Frame m) : DigestCache :=
  ⟨⟨bits (site.get f)⟩,⟨bits (mask.get f)⟩,fun i => digest ((slots i).get f)⟩

def physical (site : Layout 32 m) (mask : Layout 8 m) (slots : Fin 7 → Layout 256 m) (f : Frame m) : CSource.Sighash.Cache :=
  ⟨⟨bits (site.get f)⟩,⟨bits (mask.get f)⟩,fun i => ⟨digest ((slots i).get f),by simp [digest]⟩⟩

@[simp] theorem physical_view (site : Layout 32 m) (mask : Layout 8 m) (slots : Fin 7 → Layout 256 m) (f : Frame m) :
    (physical site mask slots f).view=view site mask slots f := rfl

theorem slot_eq (site : Layout 32 m) (mask : Layout 8 m) (slots : Fin 7 → Layout 256 m) (f : Frame m) (i : Fin 7) :
    (view site mask slots f).slots i=SignatureStream.value f (SignatureStream.bytes (slots i)) := by
  simp only [view,digest,SignatureStream.value,SignatureStream.bytes,List.map_ofFn]
  rfl

private theorem separate (left : Layout n m) (right : Layout k m) (ap : before left right) (f : Frame m)
    (value : Frame k) : left.get (right.put f value)=left.get f := by funext i; simp [Layout.get,Layout.put,ap i]

private theorem positions (a b : Frame 32) : (∀ i,a i=b i) ↔ (⟨bits b⟩ : UInt32)=⟨bits a⟩ := by
  constructor
  · intro h; rw [funext h]
  · intro h i; exact (bits_at a i).symm.trans ((congrArg (fun (v : UInt32) => v.toBitVec.getLsbD i.val) h.symm).trans (bits_at b i))

/-- Observe every field of the imported C cache after a physical site
selection. The seven digest rows may contain arbitrary previous values. -/
theorem select_source (site fresh : Layout 32 m) (mask : Layout 8 m) (slots : Fin 7 → Layout 256 m) (f : Frame m)
    (old : before fresh site) (apart : before fresh mask) (maskOld : before mask site)
    (slotsOld : ∀ i,before (slots i) site) (slotsMask : ∀ i,before (slots i) mask)
    (c : CSource.Sighash.Cache) (enc : view site mask slots f=c.view) :
    (run (select site fresh mask) f).map (view site mask slots)=some (CSource.Sighash.select c ⟨bits (fresh.get f)⟩).view := by
  rw [select_eq _ _ _ _ old apart,CSource.Sighash.select_view,←enc]
  rw [Native.DigestCache.select]
  change _=some (if (⟨bits (fresh.get f)⟩ : UInt32)=⟨bits (site.get f)⟩ then _ else _)
  have same := positions (site.get f) (fresh.get f)
  by_cases eq : ∀ i,(site.get f) i=(fresh.get f) i
  · rw [if_pos eq,if_pos (same.mp eq)]
    simp [view,separate _ _ maskOld,separate _ _ (slotsOld _),funext eq]
  · have zero : (bits (fun _ : Fin 8 => false))=0 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [bits_at _ ⟨j,hj⟩]; simp
    simp only [if_neg eq,if_neg (fun h => eq (same.mpr h)),Option.map_some,view,Layout.get_put,
      separate _ _ maskOld,separate _ _ (slotsOld _),separate _ _ (slotsMask _),zero]
    rfl

end RegScript.NanoBase.SiteCache
