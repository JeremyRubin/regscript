import RegScript.Nano.Hashing.NodeHash
import RegScript.CValueSlice
import RegScript.BaseRounds

namespace RegScript.NanoBase.WalkHashOps
open CandidateProbe ControlBranch OperandFrame VM

def Prefix (w : Layout width m) (f : Frame m) (xs : Bytes) : Prop :=
  ∀ pos (inside : pos<xs.length) (j : Fin 8),(prefixByte pos j).read ((data w).get f)=xs[pos].toBitVec.getLsbD j.val

theorem addressBit (n width pos : Nat) (i : Fin 8) (inside : pos<width) :
    ((bigEndian n width)[pos]'(by simpa [bigEndian] using inside)).toBitVec.getLsbD i.val =
      n.testBit (8*(width-1-pos)+i.val) := by
  rw [bigEndian_byte n width pos inside]
  change (BitVec.ofNat 8 (n >>> (8*(width-1-pos)))).getLsbD i.val=_
  rw [BitVec.getLsbD_ofNat,Nat.testBit_shiftRight]
  simp [i.isLt,Nat.add_comm]

private theorem chainInput (w : Layout width m) (f : Frame m) (pre xs : Bytes) (n step : Nat)
    (prefix_ : Prefix w f pre) (value : valueOf ((data w).inside node) f=xs) (fit : xs.length≤520)
    (pos : Nat) (ok : pos<(pre++bigEndian step n++xs).length) (j : Fin 8) :
    (chainMessage pre.length n step pos j).read ((data w).get f)=(pre++bigEndian step n++xs)[pos].toBitVec.getLsbD j.val := by
  have addressLength : (bigEndian step n).length=n := by simp [bigEndian]
  by_cases head : pos<pre.length
  · rw [chainMessage,if_pos head,List.getElem_append_left (by simp;omega),List.getElem_append_left head]
    exact prefix_ pos head j
  by_cases addr : pos<pre.length+n
  · rw [chainMessage,if_neg head,if_pos addr,List.getElem_append_left (by simp [addressLength];omega),
      List.getElem_append_right (Nat.le_of_not_gt head)]
    simp only [Source.read,addressBit step n (pos-pre.length) j (by omega),show n-1-(pos-pre.length)=pre.length+n-1-pos by omega]
  · rw [chainMessage,if_neg head,if_neg addr,List.getElem_append_right (by simp [addressLength];omega)]
    simp only [List.length_append,addressLength,←Nat.sub_sub]
    apply rowInput w node f xs value fit


private theorem adjacent (a b : Nat) : before (Product.left a b) (Product.right a b) :=
  fun i => by simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]

theorem prefixKept (w : Layout width m) (f g : Frame m) (pre : Bytes) (input : Prefix w f pre) (fit : pre.length≤1024)
    (keep : ∀ j,(sha w).localPin j=none → ((data w).inside node).localPin j=none → g j=f j) : Prefix w g pre := by
  let b := (data w).inside buffer
  have noSha : before b (sha w) := fun j => dataBeforeSha w (buffer.pin j)
  have noNode : before b ((data w).inside node) := by
    apply embedding_before;apply outside_embedding
    apply before_symm
    exact adjacent _ _
  intro pos inside j
  rw [←input pos inside j]
  have bound : pos<1024 := by omega
  simp only [prefixByte,WalkSegments.byte,bound,dif_pos,Source.read]
  exact keep _ (noSha ⟨8*pos+j.val,by have := j.isLt;change _<1024*8;omega⟩) (noNode ⟨_,_⟩)

/-- Follow each addressed SHA round and its narrowing back into the
same node row. All rounds read the original prefix bytes. -/
theorem chainSteps_eq (w : Layout width m) (ctx : Context) (auth : ctx.sha256=Hash.sha256) (pre : Bytes) (width_ size : Nat)
    (next : Plan m) (rounds first : Nat) (f : Frame m) (xs : Bytes) (prefix_ : Prefix w f pre) (room : pre.length≤1024)
    (value : valueOf ((data w).inside node) f=xs) (len : xs.length=size) (fit : size≤32) :
    ∃ g v, BaseMode.chain ctx pre width_ size first rounds xs=some v ∧ eval (chainSteps w pre.length width_ size next rounds first) f=eval next g ∧
      valueOf ((data w).inside node) g=v ∧ Prefix w g pre ∧ ∀ j,w.localPin j=none → g j=f j := by
  induction rounds generalizing first f xs with
  | zero => exact ⟨f,xs,rfl,rfl,value,prefix_,fun _ _ => rfl⟩
  | succ k ih =>
    let message := pre++bigEndian first width_++xs
    let hashed := (Hash.sha256 message).take size
    have length : message.length=pre.length+width_+size := by simp [message,bigEndian,len,Nat.add_assoc]
    have narrow : hashed.length=size := by simp [hashed,Nat.min_eq_left fit]
    obtain ⟨mid,ran,nodeRow,keep⟩ := hash_eq w size _ message f fit (chainInput w f pre xs width_ first prefix_ value (by omega))
    have read : valueOf ((data w).inside node) mid=hashed := by
      rw [valueOf,nodeRow,BankProgram.decode_encode _ _ (by change hashed.length≤520;omega) (by change hashed.length≤520;omega)]
    obtain ⟨g,v,source,machine,end_,bytes,out⟩ := ih (first+1) mid hashed (prefixKept w f mid pre prefix_ room keep) read narrow
    refine ⟨g,v,?_,?_,end_,bytes,?_⟩
    · change (hashN ctx size message).bind (fun z => BaseMode.chain ctx pre width_ size (first+1) k z)=_
      have one : hashN ctx size message=some hashed := by simp [hashN,auth,guard,hashed]
      rw [one,Option.bind_some,source]
    · rw [chainSteps,eval,←length,ran,Option.bind_some,machine]
    · intro j off
      exact (out j off).trans (keep j (by change (w.localPin j).bind _=none;rw [off];rfl)
        (by change ((w.localPin j).bind _).bind _=none;rw [off];rfl))

end RegScript.NanoBase.WalkHashOps
