import RegScript.Nano.Walk.Digest

namespace RegScript.NanoBase.WalkSha
open ControlBranch CandidateProbe OperandFrame

private theorem bytes_eq (x : BitVec 256) :
    (List.ofFn fun i : Fin 32 => (⟨x.extractLsb' (8*(31-i.val)) 8⟩ : UInt8))=ShaMessage.decode x := by
  let word := fun off => x.extractLsb' off 32
  let part := fun (w : UInt32) (i : Nat) => UInt8.ofNat (w.toNat >>> (8*i))
  have split (off idx : Nat) (h : 8*idx+8≤32) :
      part ⟨word off⟩ idx=⟨x.extractLsb' (off+8*idx) 8⟩ := by
    change UInt8.ofBitVec ((x.extractLsb' off 32).extractLsb' (8*idx) 8)=_
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [hk,show 8*idx+k<32 by omega,Nat.add_assoc]
  change _ = ([224,192,160,128,96,64,32,0] : List Nat).flatMap
    (fun o => [part ⟨word o⟩ 3,part ⟨word o⟩ 2,part ⟨word o⟩ 1,part ⟨word o⟩ 0])
  simp only [split _ 3 (by decide),split _ 2 (by decide),split _ 1 (by decide),split _ 0 (by decide)]
  rfl

def digestBytes (f : Frame width) : Bytes :=
  List.ofFn fun i : Fin 32 => (⟨bits (fun j => (digestPin i.val j).read f)⟩ : UInt8)

theorem digestBytes_eq (f : Frame width) : digestBytes f=ShaMessage.decode (bits (state.get f)) := by
  rw [←bytes_eq,digestBytes]
  apply congrArg List.ofFn
  funext i
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb',show decide (j<8)=true from decide_eq_true hj,Bool.true_and,
    bits_at _ (⟨8*(31-i.val)+j,by have := i.isLt; omega⟩ : Fin 256),bits_at _ ⟨j,hj⟩]
  simp [digestPin,i.isLt,Source.read,Layout.get]

theorem digest_pins (src : Layout n m) (wire : Nat → Fin 8 → Source n) (w : Layout width m)
    (xs : Bytes) (f : Frame m) (off : ReadOnly src wire w xs.length)
    (encoded : ∀ pos (h : pos<xs.length) (i : Fin 8), (wire pos i).read (src.get f)=xs[pos].toBitVec.getLsbD i.val) :
    ∃ g, eval (digest src wire xs.length w) f=some g ∧ digestBytes (w.get g)=Hash.sha256 xs ∧
      ∀ j, w.localPin j=none → g j=f j := by
  obtain ⟨g,ran,out,keep⟩ := digest_eq src wire w xs f off encoded
  exact ⟨g,(correct ..).symm.trans ran,(digestBytes_eq _).trans out,keep⟩

end RegScript.NanoBase.WalkSha
