import RegScript.NanoWalkTransaction
import RegScript.NanoSignatureSchedule
import RegScript.NanoSignatureFrame

namespace RegScript.NanoBase.WalkTransaction
open CandidateProbe TransactionFields SignatureTemplate ControlBranch OperandFrame

def signaturePorts {s : Shape} {ann : Option Nat} (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m) : SignatureFrame.Ports s ann m :=
  ⟨raw,leaf,a,fun i j => (site w).pin ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩⟩

private theorem values {s : Shape} {ann : Option Nat} (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m) (f : Frame m) (k : Part s) :
    SignatureStream.value f (fields s ann raw leaf a w k)=(SignatureFrame.part (signaturePorts raw leaf a w) k).map (octet f) := by
  cases k <;> simp only [fields,lane,SignatureFrame.part,SignatureStream.value,List.map_ofFn] <;> rfl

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
    (memory : ∀ k,SignatureStream.Free (sha w) (fields (shape tx) (ann.map List.length) raw leafBits annex w k))
    (temps : ∀ i k,SignatureStream.Free (temp w i) (fields (shape tx) (ann.map List.length) raw leafBits annex w k))
    (work : ∀ i,before (sha w) (temp w i)) (pair : ∀ i j,i≠j → before (temp w i) (temp w j))
    (output : before (sha w) (slot w cell)) :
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
    obtain ⟨g,ran,out,_⟩ := SignatureStream.plan_eq (sha w) (temp w) _ memory temps work pair v
      (SignatureStream.make_fits _ _ _ _ _ h) (slot w cell) output f
    rw [ran,Option.map_some,Option.map_some,out,funext data]

end RegScript.NanoBase.WalkTransaction
