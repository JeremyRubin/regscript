import RegScript.Nano.Values.SumFold
import RegScript.Nano.Values.SumSource

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkSum
open CandidateProbe OperandFrame ControlBranch

/-- Initialize the accumulator and pivot directly from the admitted
opcode. Run every live source byte before entering the publication arm. -/
theorem accumulate (src : Layout k m) (wire : Fin 8 → Fin k) (r : Layout Width m) (w : Layout width m)
    (apart : before r w) (readOnly : before src w) (f : Frame m) (x : Bytes) (p : UInt8)
    (input : valueOf r f=x) (small : x.length≤64) (pivot_ : octet (src.get f) wire=p) :
    let init := (WalkBank.setWord (sum w) 0).seq (src.load (pivot w) (fun j => .pin (wire j)) (List.finRange 8))
    ∃ g,(∀ next, (run init f).bind (eval ((List.range x.length).foldr (one r w) next))=eval next g) ∧
      (bits ((sum w).get g)).toNat=total x p ∧ ∀ j,w.localPin j=none → g j=f j := by
  dsimp only
  let clear := (sum w).put f (fun j => (0:Nat).testBit j.val)
  have cleared : run (WalkBank.setWord (sum w) 0) f=some clear := by rw [WalkBank.setWord,Layout.link_eq,Product.constant_eq];rfl
  let q := fun j => src.get f (wire j)
  let ready := (pivot w).put clear q
  have clean : before src (sum w) := outside_embedding _ _ _ (outside_embedding _ _ _ readOnly)
  have untouched : src.get clear=src.get f := by funext j;simp [clear,Layout.get,Layout.put,clean j]
  have set := Layout.load_all src (pivot w) (outside_embedding _ _ _ (outside_embedding _ _ _ readOnly)) (fun j => .pin (wire j)) clear
  rw [untouched] at set
  have keep {j} (off : w.localPin j=none) : ready j=f j := by
    simp [ready,clear,Layout.put,pivot,sum,packet,Layout.inside,off]
  have zero : (bits ((sum w).get ready)).toNat=0 := by
    have eq : (sum w).get ready=(sum w).get clear := funext fun j => by simp [ready,Layout.get,Layout.put,(before_symm _ _ (pivotSum w)) j]
    rw [eq,show (sum w).get clear=_ from Layout.get_put ..]
    have val : bits (fun j : Fin 16 => (0:Nat).testBit j.val)=0 := by
      apply BitVec.eq_of_getLsbD_eq;intro j hj;rw [bits_at _ ⟨j,hj⟩];simp
    rw [val];rfl
  have byte : bits ((pivot w).get ready)=p.toBitVec := by rw [show (pivot w).get ready=q from Layout.get_put ..];exact congrArg UInt8.toBitVec pivot_
  have xs : valueOf r ready=x := (congrArg (BankProgram.decodeRow 520) (funext fun k => keep (apart k))).trans input
  obtain ⟨g,fold,computed,stable⟩ := fold_eq r w apart p x 0 0 ready zero byte (by simpa using xs) (by omega) (by omega)
  refine ⟨g,?_,computed,fun j off => (stable j off).trans (keep off)⟩
  intro next
  change (((run (WalkBank.setWord (sum w) 0) f).bind (run _)).bind _)=_
  rw [cleared,Option.bind_some,set,Option.bind_some]
  simpa only [List.range_eq_range',ready,q,Source.read] using fold next

end RegScript.NanoBase.WalkSum
