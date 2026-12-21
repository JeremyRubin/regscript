import RegScript.Nano.Walk.Transaction
import RegScript.Nano.Signature.Schedule
import RegScript.Nano.Signature.Frame

namespace RegScript.NanoBase.WalkTransaction
open CandidateProbe TransactionFields SignatureTemplate ControlBranch OperandFrame

def signaturePorts {s : Shape} {ann : Option Nat} (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m) : SignatureFrame.Ports s ann m :=
  ⟨raw,leaf,a,fun i j => (site w).pin ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩⟩

theorem current_site {s : Shape} {ann : Option Nat} (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m) (f : Frame m) :
    (SignatureFrame.part (signaturePorts (s:=s) (ann:=ann) raw leaf a w) .site).map (octet f)=
      Host.le 4 (bits ((site w).get f)).toNat := by
  apply List.ext_getElem
  · simp [SignatureFrame.part,Host.le]
  · intro i hi _
    have bound : i<4 := by simpa [SignatureFrame.part] using hi
    simp only [SignatureFrame.part,signaturePorts,List.getElem_map,List.getElem_ofFn,Host.le,List.getElem_range]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [octet_at _ _ ⟨j,hj⟩]
    change _=(BitVec.ofNat 8 ((bits ((site w).get f)).toNat >>> (8*i))).getLsbD j
    rw [BitVec.getLsbD_ofNat,Nat.testBit_shiftRight]
    simp only [hj,decide_true,Bool.true_and]
    exact (bits_at ((site w).get f) ⟨8*i+j,by omega⟩).symm

private theorem values {s : Shape} {ann : Option Nat} (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m) (f : Frame m) (k : Part s) :
    SignatureStream.value f (fields s ann raw leaf a w k)=(SignatureFrame.part (signaturePorts raw leaf a w) k).map (octet f) := by
  cases k <;> simp only [fields,lane,SignatureFrame.part,SignatureStream.value,List.map_ofFn] <;> rfl

private theorem freeLane (l : Layout k m) (p : Fin b → BytePins m) (outside : ∀ i j,l.localPin (p i j)=none) :
    SignatureStream.Free l (lane p) := by
  intro b mem i j eq
  obtain ⟨ix,rfl⟩ := List.mem_ofFn.mp mem
  cases eq; exact outside ix i

private theorem fields_free {s : Shape} {ann : Option Nat} (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m)
    (l : Layout len m) (off : ∀ j,w.localPin j=none → l.localPin j=none) (distinct : before (site w) l)
    (original : before raw w) (leafSafe : ∀ i b,w.localPin (leaf i b)=none)
    (annSafe : ∀ i b,w.localPin (a i b)=none) (k : Part s) : SignatureStream.Free l (fields s ann raw leaf a w k) := by
  cases k with
  | tx key => exact freeLane _ _ (fun i j => off _ (original (pin s key i j)))
  | leaf => exact freeLane _ _ (fun i j => off _ (leafSafe i j))
  | annex => exact freeLane _ _ (fun i j => off _ (annSafe i j))
  | site => exact freeLane _ _ (fun _ _ => distinct _)

/-- A cold lookup only changes the compressor, intermediate digest
rows and its selected cache slot. The next opcode retains its original
transaction and all other machine state. -/
theorem freshDigest_preserves (s : Shape) (ann : Option Nat) (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m)
    (i : Fin s.inputs.length) (flag : UInt8) (cell : Fin 7) (f g : Frame m)
    (original : before raw w) (leafSafe : ∀ i j,w.localPin (leaf i j)=none)
    (annSafe : ∀ i j,w.localPin (a i j)=none)
    (ran : eval (freshDigest s ann raw leaf a w i flag cell) f=some g) :
    ∀ j,(slot w cell).localPin j=none → (sha w).localPin j=none → (∀ i,(temp w i).localPin j=none) → g j=f j := by
  unfold freshDigest at ran
  cases h : make s i ann flag with
  | none => rw [h] at ran; contradiction
  | some v =>
    rw [h] at ran
    have memory := fields_free raw leaf a w (sha w) (off_sha w) (site_work w) original leafSafe annSafe
    have temps (i : Fin 7) := fields_free raw leaf a w (temp w i) (off_temp w i) (site_temp w i) original leafSafe annSafe
    obtain ⟨r,completed,_,keep⟩ := SignatureStream.plan_eq (sha w) (temp w) _ memory temps (work_temp w) (temp_pair w) v
      (SignatureStream.make_fits _ _ _ _ _ h) (slot w cell) (work_slot w cell) f
    rw [completed] at ran; cases ran; exact keep

/-- This is the cache-miss arm called by the ordinary opcode. All
transaction fields, previous intermediate hashes and the current site
are read from the same caller frame. -/
theorem freshDigest_eq (tx : Host.Tx) (idx : UInt32) (valid : idx.toNat<(shape tx).inputs.length)
    (leaf : Bytes) (ann : Option Bytes) (siteValue : UInt32) (flag : UInt8) (cell : Fin 7)
    (raw : Layout (total (shape tx)*8) m) (leafBits : Fin 32 → BytePins m)
    (annex : Fin ((ann.map List.length).getD 0) → BytePins m) (w : Layout width m) (f : Frame m)
    (source : raw.get f=encode tx idx)
    (leafOK : (List.ofFn leafBits).map (octet f)=leaf)
    (annOK : (List.ofFn annex).map (octet f)=ann.getD [])
    (siteOK : (SignatureFrame.part (signaturePorts raw leafBits annex w) .site).map (octet f)=Host.le 4 siteValue.toNat)
    (original : before raw w) (leafSafe : ∀ i j,w.localPin (leafBits i j)=none)
    (annSafe : ∀ i j,w.localPin (annex i j)=none) :
    (eval (freshDigest (shape tx) (ann.map List.length) raw leafBits annex w ⟨idx.toNat,valid⟩ flag cell) f).map
      (fun g => SignatureStream.value g (SignatureStream.bytes (slot w cell))) =
      Host.sighash Hash.sha256 tx idx leaf ann siteValue.toNat flag := by
  let p := signaturePorts (s:=shape tx) (ann:=ann.map List.length) raw leafBits annex w
  have data (k : Part (shape tx)) : SignatureStream.value f (fields (shape tx) (ann.map List.length) raw leafBits annex w k)=
      SignatureTemplate.fields tx idx leaf ann siteValue k := by
    rw [values]; cases k with
    | tx key => exact SignatureFrame.tx_eq tx idx p f source key
    | leaf => exact leafOK
    | annex => exact annOK
    | site => exact siteOK
  rw [←make_eq tx idx valid leaf ann siteValue flag]
  unfold freshDigest
  cases h : make (shape tx) ⟨idx.toNat,valid⟩ (ann.map List.length) flag with
  | none => rfl
  | some v =>
    have memory := fields_free raw leafBits annex w (sha w) (off_sha w) (site_work w) original leafSafe annSafe
    have temps (i : Fin 7) := fields_free raw leafBits annex w (temp w i) (off_temp w i) (site_temp w i) original leafSafe annSafe
    obtain ⟨g,ran,out,_⟩ := SignatureStream.plan_eq (sha w) (temp w) _ memory temps (work_temp w) (temp_pair w) v
      (SignatureStream.make_fits _ _ _ _ _ h) (slot w cell) (work_slot w cell) f
    rw [ran,Option.map_some,Option.map_some,out,funext data]

end RegScript.NanoBase.WalkTransaction
