import RegScript.Nano.Path.Workspace

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace RegScript.NanoBase.WalkHashOps
open OperandFrame VM CandidateProbe ControlBranch

private theorem shifted (x level : Nat) : (x >>> level)/2=x >>> (level+1) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_succ]

private theorem parity (x level : Nat) : ((x >>> level)%2==0)= !(x.testBit level) := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  by_cases zero : x/2^level%2=0 <;>simp [zero,show x/2^level%2=1 ↔ ¬x/2^level%2=0 by omega]

theorem pathSteps_eq (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (apart : before p.source w)
    (ctx : Context) (auth : ctx.sha256=Hash.sha256) (pre idx stream : Bytes) (aw size pos : Nat) (next : Plan m)
    (fit : size≤32) (small : idx.length≤520) (room : pre.length≤1024)
    (depth level : Nat) (f : Frame m) (xs : Bytes) (st : Machine) (bytes : UlebSelect.Encoded p.stream (p.source.get f) stream)
    (pref : Prefix w f pre) (index : valueOf ((data w).inside indexRow) f=idx)
    (value : valueOf ((data w).inside node) f=xs) (len : xs.length=size)
    (available : pos+(level+depth)*size≤stream.length) (enough : depth*size≤st.stream.length)
    (input : (stream.drop (pos+level*size)).take (depth*size)=st.stream.take (depth*size)) :
    ∃ g v t,pathLevels ctx pre aw size level (unsigned idx >>> level) depth xs st=some (v,t) ∧
      eval (pathSteps p w pos pre.length idx.length aw size next depth level) f=eval next g ∧
      valueOf ((data w).inside node) g=v ∧ ∀ j,w.localPin j=none → g j=f j := by
  induction depth generalizing level f xs st with
  | zero => exact ⟨f,xs,st,rfl,rfl,value,fun _ _ => rfl⟩
  | succ d ih =>
    let start := pos+level*size
    let sib := (stream.drop start).take size
    let sibling := (data w).inside temp
    have indexRoom : start+size≤stream.length := by simp only [Nat.add_mul,Nat.succ_mul] at available;dsimp [start];omega
    have sizeOk : size≤st.stream.length := by rw [Nat.succ_mul] at enough;omega
    have sibSize : sib.length=size := by simp [sib];omega
    have fromStream : sib=st.stream.take size := by
      simpa only [sib,start,List.take_take,Nat.min_eq_left (show size≤(d+1)*size by rw [Nat.succ_mul];omega)] using congrArg (List.take size) input
    let mid := sibling.put f (BankProgram.encodeValue 520 sib)
    have free : before p.source sibling := outside_embedding _ _ _ (outside_embedding w _ _ apart)
    have loaded : run (p.source.load sibling (LiteralRow.pins p.stream start size) (List.finRange Width)) f=some mid := by
      rw [Layout.load_all p.source sibling free,LiteralRow.pins_eq p.stream (p.source.get f) stream bytes start size (by omega) indexRoom]
    have same {k : Nat} (a : Layout k Data) (h : before a temp) : ((data w).inside a).get mid=((data w).inside a).get f := by
      funext j
      have away : sibling.localPin (((data w).inside a).pin j)=none := embedding_before (data w) a temp h j
      simp only [mid,Layout.get,Layout.put,away]
    have idx_ : valueOf ((data w).inside indexRow) mid=idx := (congrArg (BankProgram.decodeRow 520) (same _ indexTemp)).trans index
    have node_ : valueOf ((data w).inside node) mid=xs := (congrArg (BankProgram.decodeRow 520) (same _ nodeTemp)).trans value
    have pre_ := keepPrefix pref (same _ bufferTemp)
    have other : valueOf sibling mid=sib := by rw [valueOf,Layout.get_put,BankProgram.decode_encode _ _ (by omega) (by omega)]
    obtain ⟨g,run_,out,keep⟩ := parentHash_eq w mid pre idx xs sib aw size level pre_ idx_ small node_ other len sibSize fit
    let address := unsigned idx >>> (level+1)
    let pair := if (unsigned idx).testBit level then sib++xs else xs++sib
    let msg := pre++bigEndian (level+1) aw++bigEndian address aw++pair
    let result := (Hash.sha256 msg).take size
    have count : result.length=size := by simp [result,Nat.min_eq_left fit]
    have nodeValue : valueOf ((data w).inside node) g=result := by
      rw [valueOf,out,BankProgram.decode_encode 520 result (by omega) (by omega)]
    have ext : ∀ j,w.localPin j=none → g j=f j := by
      intro j away
      have off {k : Nat} (sub : Layout k Data) : ((data w).inside sub).localPin j=none := by change ((w.localPin j).bind _).bind _=none;rw [away];rfl
      rw [keep j (by change (w.localPin j).bind _=none;rw [away];rfl) (off node)]
      exact show mid j=f j by simp only [mid,Layout.put,show sibling.localPin j=none from off temp]
    have scan : p.source.get g=p.source.get f := funext fun j => ext _ (apart j)
    have readIdx : ((data w).inside indexRow).get g=((data w).inside indexRow).get mid :=
      funext fun j => keep _ (dataBeforeSha w (indexRow.pin j))
        (embedding_before (data w) indexRow node (before_symm _ _ nodeIndex) j)
    let rest := {st with stream:=st.stream.drop size}
    have advance : pos+(level+1)*size=start+size := by simp [start,Nat.succ_mul,Nat.add_assoc]
    have tail : (stream.drop (pos+(level+1)*size)).take (d*size)=rest.stream.take (d*size) := by
      rw [advance]
      simpa [rest,start,List.drop_take,List.drop_drop,Nat.succ_mul,Nat.add_comm size] using congrArg (List.drop size) input
    obtain ⟨z,v,t,rec_,loop_,end_,kept⟩ := ih (level+1) g result rest (scan ▸ bytes)
      (prefixKept w mid g pre pre_ room keep) ((congrArg (BankProgram.decodeRow 520) readIdx).trans idx_) nodeValue count
      (by simpa only [Nat.add_assoc,show 1+d=d+1 by omega] using available)
      (by change d*size≤(st.stream.drop size).length;rw [Nat.succ_mul] at enough;simp;omega) tail
    refine ⟨z,v,t,?_,?_,end_,fun j away => (kept j away).trans (ext j away)⟩
    · simp only [pathLevels,Machine.read,if_pos (show size≤520 ∧ size≤st.stream.length from ⟨by omega,sizeOk⟩),bind,Option.bind_some,shifted,parity,←fromStream]
      have ordered : (if !(unsigned idx).testBit level then xs++sib else sib++xs)=pair := by unfold pair;cases (unsigned idx).testBit level <;>rfl
      rw [ordered]
      have digest : hashN ctx size msg=some result := by simp [hashN,auth,guard,result]
      rw [show hashN ctx size (pre++bigEndian (level+1) aw++bigEndian (unsigned idx >>> (level+1)) aw++pair)=some result from digest]
      exact rec_
    · rw [pathSteps,eval,Layout.eval_loadPlan,loaded,Option.bind_some,eval,run_,Option.bind_some,loop_]

end RegScript.NanoBase.WalkHashOps
