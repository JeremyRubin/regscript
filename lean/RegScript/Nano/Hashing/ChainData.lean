import RegScript.Nano.Hashing.PublishHash
import RegScript.Nano.Segments.GatherCount
import RegScript.Nano.Hashing.ChainSteps

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe ControlBranch OperandFrame WalkHashOps TapeWalk TapeRefinement ReleaseMachine

private abbrev cs := RawSpend.cells

def chainData (s : PresentedFrame.Shape) (extra dst aw size first rounds at_ end_ : Nat) : Plan (M s extra) :=
  let p := PresentedExecution.ports s cs extra
  let w := hashArea s extra
  WalkHashOps.gather p w (by decide) at_ end_ (1024-aw-size) fun used parts =>
    if parts>62 then WalkValue.fail else (hashCharge s extra (Compute.chain used parts aw size rounds) rounds (rounds*Compute.blocks (used+aw+size))).seq
      (chainSteps w used aw size (writeNode p w (by decide) dst) rounds first)

def chainEnd (ctx : VM.Context) (dst aw size first rounds : Nat) (x : Bytes) (qs : List Bytes) (st : ReleaseMachine.State) :
    Option ReleaseMachine.State :=
  if qs.length≤62 then (BaseMode.chain ctx qs.flatten aw size first rounds x).bind fun v =>
    finishHash dst v (Compute.chain qs.flatten.length qs.length aw size rounds) rounds (rounds*Compute.blocks (qs.flatten.length+aw+size)) st
  else none

private theorem chainSize (ctx : VM.Context) (pre : Bytes) (aw size : Nat) (auth : ctx.sha256=Hash.sha256)
    (fit : size≤32) (rounds first : Nat) (x : Bytes) (len : x.length=size) (v : Bytes)
    (done_ : BaseMode.chain ctx pre aw size first rounds x=some v) : v.length=size := by
  induction rounds generalizing first x with
  | zero => change some x=some v at done_;cases done_;exact len
  | succ k ih =>
    let msg := pre++VM.bigEndian first aw++x
    let out := (Hash.sha256 msg).take size
    have hashed : VM.hashN ctx size msg=some out := by simp [VM.hashN,auth,out,guard]
    change (VM.hashN ctx size msg).bind (fun z => BaseMode.chain ctx pre aw size (first+1) k z)=some v at done_
    rw [hashed,Option.bind_some] at done_
    exact ih (first+1) out (by simp [out,Nat.min_eq_left fit]) done_

theorem chainData_eq (i : Input s extra) (regions : BorrowedRegions i) (refs os) (o pc len : Nat)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (held : holds i refs os f st) (pos : Positioned (ports s extra) o pc len os f)
    (ctx : VM.Context) (auth : ctx.sha256=Hash.sha256) (dst aw size first rounds at_ : Nat) (x : Bytes)
    (sizeBound : size≤32) (awBound : aw≤8) (steps : rounds≤255) (lenX : x.length=size)
    (node_ : valueOf ((data (hashArea s extra)).inside node) f=x)
    (count : UInt8) (tags : Bytes) (code : st.code=count::tags) (wire : GatherBytes i refs os at_ (count::tags)) (num : count.toNat=tags.length) :
    Option.Rel (holds i refs os) (eval (chainData s extra dst aw size first rounds at_ (at_+1+tags.length)) f)
      ((WalkSegments.limited os.head? (1024-aw-size) st).bind fun q => chainEnd ctx dst aw size first rounds x q.1 q.2) := by
  let w := hashArea s extra
  let p := PresentedExecution.ports s cs extra
  unfold chainData WalkHashOps.gather
  apply gatherCount i regions refs os o pc len (1024-aw-size) (by omega) _ _ _ count tags at_ f st wire code num held pos
  intro g qs t empty live _ encoded saved bytes parts
  by_cases many : qs.length>62
  · rw [if_pos many,chainEnd,if_neg (by omega)];exact .none
  rw [if_neg many,chainEnd,if_pos (by omega)]
  have source : valueOf ((data w).inside node) g=x := (congrArg (BankProgram.decodeRow 520) saved.1).trans node_
  let tail_ := writeNode p w (by decide) dst
  obtain ⟨_,v,rounds_,_,_,_,_⟩ := chainSteps_eq w ctx auth qs.flatten aw size tail_ rounds first g x encoded (by omega) source lenX sizeBound
  rw [rounds_,Option.bind_some]
  have sizeV : v.length=size := by
    exact chainSize ctx qs.flatten aw size auth sizeBound rounds first x lenX v rounds_
  have length_ : qs.flatten.length+aw+size≤1024 := by omega
  let blocks := Compute.blocks (qs.flatten.length+aw+size)
  have work : blocks≤17 := by dsimp [blocks,Compute.blocks];omega
  have upper : rounds*blocks≤255*17 := Nat.mul_le_mul steps work
  have extraWork : (rounds-1)*qs.length≤255*62 := Nat.mul_le_mul (by omega) (by omega)
  apply publishHash i regions refs os g t live empty dst (Compute.chain qs.flatten.length qs.length aw size rounds) rounds (rounds*blocks)
    (by change 1+(qs.length+2+7)/8+rounds*blocks+((rounds-1)*qs.length+7)/8<2^32;omega) v (by omega)
  intro mid stable
  have fixed := hashRetained s extra stable
  have read {k : Nat} (a : Layout k Data) : ((data w).inside a).get mid=((data w).inside a).get g :=
    congrArg (fun z => a.get ((Product.left Data WalkSha.width).get z)) fixed
  obtain ⟨out,v',refined,ran,written,_,keep⟩ := chainSteps_eq w ctx auth qs.flatten aw size tail_ rounds first mid x
    (keepPrefix encoded (read buffer)) (by omega) ((congrArg (BankProgram.decodeRow 520) (read node)).trans source) lenX sizeBound
  have eq := Option.some.inj (refined.symm.trans rounds_)
  exact ⟨out,ran,written.trans eq,keep⟩

end RegScript.NanoBase.MountedTrace
