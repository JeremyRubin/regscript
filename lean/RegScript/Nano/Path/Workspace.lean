import RegScript.Nano.Path.Parent
import RegScript.Nano.Segments.SegmentAppend
import RegScript.Nano.Transaction.Trace

namespace RegScript.NanoBase.WalkHashOps
open OperandFrame VM ControlBranch

private theorem adjacent (a b : Nat) : before (Product.left a b) (Product.right a b) :=
  fun i => by simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]

theorem nodeTemp : before node temp := by
  let r := Product.left (Width+(Width+Width)) WalkSegments.Buffer
  change before (r.inside (Product.left Width (Width+Width))) ((r.inside (Product.right Width (Width+Width))).inside _)
  rw [Layout.inside_assoc]
  apply embedding_before;apply outside_embedding;exact adjacent _ _

theorem indexTemp : before indexRow temp := by apply embedding_before;exact adjacent _ _

theorem nodeIndex : before node indexRow := by
  let r := Product.left (Width+(Width+Width)) WalkSegments.Buffer
  change before (r.inside (Product.left Width (Width+Width))) ((r.inside (Product.right Width (Width+Width))).inside _)
  rw [Layout.inside_assoc]
  apply embedding_before;apply outside_embedding;exact adjacent _ _

theorem bufferTemp : before buffer temp := by
  apply outside_embedding;apply outside_embedding;apply before_symm;exact adjacent _ _

theorem bufferNode : before buffer node := by
  apply outside_embedding;apply before_symm;exact adjacent _ _

theorem bufferIndex : before buffer indexRow := by
  apply outside_embedding;apply outside_embedding;apply before_symm;exact adjacent _ _

theorem prefix_encoded (w : Layout width m) (f : Frame m) (xs : Bytes) :
    Prefix w f xs ↔ WalkSegments.Encoded ((data w).inside buffer) f xs := by
  have eq (i : Nat) (j : Fin 8) : (prefixByte i j).read ((data w).get f)=(WalkSegments.byte i j).read (((data w).inside buffer).get f) := by
    unfold prefixByte;cases WalkSegments.byte i j <;>rfl
  simp only [Prefix,WalkSegments.Encoded,eq]

theorem keepPrefix {w : Layout width m} {f g : Frame m} {xs : Bytes}
    (input : Prefix w f xs) (keep : ((data w).inside buffer).get g=((data w).inside buffer).get f) : Prefix w g xs := by
  rw [prefix_encoded] at input ⊢
  unfold WalkSegments.Encoded at input ⊢
  rw [keep];exact input

end RegScript.NanoBase.WalkHashOps
