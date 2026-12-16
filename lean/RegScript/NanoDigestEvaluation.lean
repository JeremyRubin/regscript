import RegScript.NanoDigestPins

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
def compiledDigest (src : Layout n m) (wire : Nat → Fin 8 → Source n) (len : Nat) (w : Layout width m)
    (apart : before src w) : Checked m where
  body _ := lower (digest src wire len w)
  evaluate f :=
    let bytes := (Hash.sha256 (message src wire len f)).toArray
    let full := Thunk.mk fun _ => eval (digest src wire len w) f
    let scratch := fun j => if (w.localPin j).isSome then
      match full.get with | some g => g j | none => false else f j
    some ((w.inside state).put scratch (stateBit bytes))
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
    cases lane : (w.inside state).localPin j with
    | some i =>
      simp only [Layout.put,lane]
      exact (congrArg g ((w.inside state).pin_read j i lane).symm).trans
        ((stateBit_eq (w.get g) i).symm.trans (congrArg (fun bs : Bytes => stateBit bs.toArray i) hash))
    | none =>
      cases scratch : w.localPin j with
      | none => simp only [Layout.put,lane,scratch,Option.isSome_none,Bool.false_eq_true,if_false];exact keep j scratch
      | some k => simp [Layout.put,lane,scratch];rfl

end RegScript.NanoBase.WalkSha
