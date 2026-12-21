import RegScript.Nano.Signature.Stream
import RegScript.Nano.Hashing.DigestPins

namespace RegScript.NanoBase.SignatureStream
open ControlBranch CandidateProbe

def oct (f : Frame n) (b : Fin 8 → Source n) : UInt8 := ⟨bits (fun j => (b j).read f)⟩
def value (f : Frame n) (xs : Lanes n) : Bytes := xs.map (oct f)

def Free (l : Layout k n) (xs : Lanes n) := ∀ b∈xs,∀ i j,b i=.pin j → l.localPin j=none

private theorem digestValue (dst : Layout 256 m) (f : Frame m) (raw : Frame WalkSha.width) :
    value (dst.put f (fun i => (WalkSha.digestPin (i.val/8) ⟨i.val%8,by omega⟩).read raw)) (bytes dst)=
      WalkSha.digestBytes raw := by
  simp only [value,bytes,List.map_ofFn,WalkSha.digestBytes]
  apply congrArg List.ofFn; funext i
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hi
  dsimp only [oct,Function.comp_apply]
  change (bits _).getLsbD j=(bits _).getLsbD j
  rw [bits_at _ ⟨j,hi⟩,bits_at _ ⟨j,hi⟩]
  change dst.get (dst.put _ _) ⟨8*i.val+j,by have := i.isLt; omega⟩=_
  rw [Layout.get_put]
  congr 2 <;> first | apply Fin.ext; change (8*i.val+j)%8=j; omega | change (8*i.val+j)/8=i.val; omega

theorem digest_eq (w : Layout WalkSha.width n) (xs : Lanes n) (dst : Layout 256 n) (f : Frame n)
    (off : Free w xs) (apart : ∀ i,dst.localPin (w.pin i)=none) :
    ∃ g,eval (digest w xs dst) f=some g ∧ value g (bytes dst)=Hash.sha256 (value f xs) ∧
      ∀ j,dst.localPin j=none → w.localPin j=none → g j=f j := by
  let wire := fun (i : Nat) (j : Fin 8) => (xs[i]?.map (fun p => p j)).getD (.literal false)
  have size : (value f xs).length=xs.length := List.length_map _
  have outside : WalkSha.ReadOnly (all n) wire w (value f xs).length := by
    intro k hk i j eq
    have pos := size ▸ hk
    rw [show wire k i=xs[k] i from by simp [wire,List.getElem?_eq_getElem pos]] at eq
    exact off xs[k] (List.getElem_mem ..) i j eq
  have data (k : Nat) (hk : k<(value f xs).length) (i : Fin 8) :
      (wire k i).read ((all n).get f)=((value f xs)[k]).toBitVec.getLsbD i.val := by
    have pos := size ▸ hk
    rw [show wire k i=xs[k] i from by simp [wire,List.getElem?_eq_getElem pos]]
    simp only [value,List.getElem_map]
    exact (bits_at (fun j => (xs[k] j).read f) i).symm
  obtain ⟨u,ran,out,keep⟩ := WalkSha.digest_pins (all n) wire w (value f xs) f outside data
  rw [size] at ran
  let source := fun (i : Fin 256) => WalkSha.digestPin (i.val/8) ⟨i.val%8,by omega⟩
  refine ⟨dst.put u (fun i => (source i).read (w.get u)),?_,?_,?_⟩
  · change (eval (WalkSha.digest (all n) wire xs.length w) f).bind (fun g => run (w.load dst source (List.finRange 256)) g)=_
    rw [ran,Option.bind_some,Layout.load_all w dst apart]
  · exact (digestValue dst u (w.get u)).trans out
  · intro j d h; simp [Layout.put,d,keep j h]

end RegScript.NanoBase.SignatureStream
