import RegScript.Nano.Hashing.DigestPins

namespace RegScript.NanoBase.WalkSha
open CandidateProbe ControlBranch OperandFrame

set_option maxRecDepth 8192

private def message (src : Layout n m) (wire : Nat → Fin 8 → Source n) (len : Nat) (f : Frame m) : Bytes :=
  List.ofFn fun pos : Fin len => ⟨bits (fun i => (wire pos.val i).read (src.get f))⟩

private def stateBit (digest : Array UInt8) (i : Fin 256) : Bool :=
  (digest[31-i.val/8]?.getD 0).toBitVec.getLsbD (i.val%8)

private theorem stateBit_eq (f : Frame width) (i : Fin 256) :
    stateBit (digestBytes f).toArray i=state.get f i := by
  have pos : 31-i.val/8<32 := by omega
  simp only [stateBit,List.getElem?_toArray,digestBytes,List.getElem?_ofFn,pos,dif_pos,Option.getD_some]
  rw [bits_at _ (⟨i.val%8,by omega⟩ : Fin 8)]
  simp only [digestPin,pos,dif_pos,Source.read,Layout.get]
  congr 2
  apply Fin.ext
  simp only
  omega

/-- A complete SHA invocation reads its message from immutable physical
pins. Cache the output state once while retaining the exact values of
all internal gates for callers that subsequently address the workspace. -/
private def digestAction (src : Layout n m) (wire : Nat → Fin 8 → Source n) (len : Nat) (w : Layout width m)
    (apart : before src w) : Checked m where
  body _ := lower (digest src wire len w)
  evaluate f :=
    let bytes := (Hash.sha256 (message src wire len f)).toArray
    let full := Thunk.mk fun _ => eval (digest src wire len w) f
    some fun j =>
      match w.localPin j with
      | none => f j
      | some k =>
        match state.localPin k with
        | some i => stateBit bytes i
        | none => match full.get with | some g => g j | none => false
  correct f := by
    let xs := message src wire len f
    have length : xs.length=len := List.length_ofFn
    have encoded (pos) (hp : pos<xs.length) (i : Fin 8) : (wire pos i).read (src.get f)=xs[pos].toBitVec.getLsbD i.val := by
      simp only [xs,message,List.getElem_ofFn,bits_at]
    obtain ⟨g,ran,hash,keep⟩ := digest_pins src wire w xs f (fun _ _ _ j _ => apart j) encoded
    rw [length] at ran
    rw [correct,ran]
    congr 1
    funext j
    cases loc : w.localPin j with
    | none => simpa only [loc] using keep j loc
    | some k =>
      cases lane : state.localPin k with
      | none => simp [lane]; rfl
      | some i =>
        have pin := (congrArg w.pin (state.pin_read k i lane)).trans (w.pin_read j k loc)
        simp only [lane]
        exact (congrArg g pin.symm).trans
          ((stateBit_eq (w.get g) i).symm.trans (congrArg (fun bs : Bytes => stateBit bs.toArray i) hash))

def compiledDigest (src : Layout n m) (wire : Nat → Fin 8 → Source n) (len : Nat) (w : Layout width m)
    (apart : before src w) : Checked m :=
  (digestAction src wire len w apart).withRegions [.layout w] (by
    intro f g ran j miss
    have off := PinRegion.local_none (l := w) (miss _ (by simp))
    cases ran
    simp [off])

end RegScript.NanoBase.WalkSha
