import RegScript.Nano.Walk.Sum
import RegScript.Nano.Values.FieldRows
import RegScript.Nano.Storage.StoreEmbedding

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkSum
open CandidateProbe OperandFrame ControlBranch

private theorem packetSlice (p : Layout w m) (f : Frame m) (at_ k : Nat) (room : at_+k≤w) :
    (bits (p.get f)).extractLsb' at_ k=bits ((p.inside (Layout.slice at_ room : Layout k w)).get f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<k)=true from decide_eq_true hi,Bool.true_and,
    bits_at _ (⟨at_+i,by omega⟩ : Fin w),bits_at _ ⟨i,hi⟩]
  rfl

theorem sides (w : Layout width m) : before (packet w) (gates w) :=
  embedding_before w _ _ (by intro j;simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt])

theorem sumValue (w : Layout width m) : before (sum w) (value w) :=
  embedding_before (packet w) _ _ (by intro j;have := j.isLt;simp [Layout.slice] <;> omega)

theorem pivotValue (w : Layout width m) : before (pivot w) (value w) :=
  embedding_before (packet w) _ _ (by intro j;have := j.isLt;simp [Layout.slice] <;> omega)

theorem pivotSum (w : Layout width m) : before (pivot w) (sum w) :=
  embedding_before (packet w) _ _ (by intro j;have := j.isLt;simp [Layout.slice] <;> omega)

def addDistance (acc : Nat) (p b : UInt8) := acc+(b.toNat-p.toNat)+(p.toNat-b.toNat)

theorem stepNat (w : Layout width m) (f : Frame m) (acc : Nat) (p b : UInt8)
    (previous : (bits ((sum w).get f)).toNat=acc)
    (byte : bits ((value w).get f)=b.toBitVec) (pivot_ : bits ((pivot w).get f)=p.toBitVec)
    (room : addDistance acc p b<2^16) :
    ∃ g,run (step w) f=some g ∧ (bits ((sum w).get g)).toNat=addDistance acc p b ∧
      (pivot w).get g=(pivot w).get f ∧ ∀ j,w.localPin j=none → g j=f j := by
  have sep := sides w
  have free : before (gates w) (sum w) := outside_embedding _ _ _ (before_symm _ _ sep)
  obtain ⟨g,ran,out,keep⟩ := PinnedWord.body_eq id expression (packet w) (gates w) (sum w) f sep free
  refine ⟨g,ran,?_,funext (fun i => keep _ (pivotSum w i) (sep ((Layout.slice 24 (by decide) : Layout 8 32).pin i))),?_⟩
  · change bits ((sum w).get g)=expression.eval (.leaf ⟨bits ((packet w).get f)⟩) at out
    rw [out,step_eq,expected,packetSlice (packet w) f 16 8 (by decide),packetSlice (packet w) f 24 8 (by decide),
      packetSlice (packet w) f 0 16 (by decide)]
    let x := bits ((value w).get f)
    let y := bits ((pivot w).get f)
    change (bits ((sum w).get f) + (if x<y then y-x else x-y).setWidth 16).toNat=_
    rw [show x=b.toBitVec from byte,show y=p.toBitVec from pivot_]
    simp only [BitVec.toNat_add,previous,BitVec.toNat_setWidth_of_le (by decide : 8≤16)]
    by_cases le : b.toBitVec<p.toBitVec
    · rw [if_pos le,BitVec.toNat_sub_of_le ((by change b.toBitVec.toNat≤p.toBitVec.toNat;exact Nat.le_of_lt le))]
      have lt : b.toNat<p.toNat := le
      change (acc+(p.toNat-b.toNat))%2^16=_
      unfold addDistance at room ⊢;omega
    · rw [if_neg le,BitVec.toNat_sub_of_le ((by change p.toBitVec.toNat≤b.toBitVec.toNat;exact Nat.le_of_not_gt le))]
      have ge : p.toNat≤b.toNat := by change p.toBitVec.toNat≤b.toBitVec.toNat;change ¬b.toBitVec.toNat<p.toBitVec.toNat at le;omega
      change (acc+(b.toNat-p.toNat))%2^16=_
      unfold addDistance at room ⊢;omega
  · intro j off
    apply keep <;> simp [sum,gates,packet,Layout.inside,off]

end RegScript.NanoBase.WalkSum
