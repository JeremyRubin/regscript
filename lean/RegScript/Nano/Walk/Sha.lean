import RegScript.Nano.Hashing.ShaDigest
import RegScript.Nano.Hashing.ShaPadding
import RegScript.Nano.Control.LocalCall
import RegScript.Nano.Walk.Value
import RegScript.Nano.Program.PortProgram

namespace RegScript.NanoBase.WalkSha
open ControlBranch OperandFrame Std.Tactic.BVDecide

/-- Eight chaining words and sixteen message words enter the same
compression circuit on every block, including the padding blocks. -/
private opaque gates : {n : Nat // n=ShaBlock.circuit.size} := ⟨_,rfl⟩
abbrev width := 768+gates.val

private def data : Layout 768 width := Product.left 768 gates.val
private def heap : Layout ShaBlock.circuit.size width :=
  (Product.right 768 gates.val).inside (Layout.slice 0 (by rw [gates.property]; omega))
def state : Layout 256 width := data.inside (Product.left 256 512)
def chunk : Layout 512 width := data.inside (Product.right 256 512)

theorem separateState : before state chunk :=
  embedding_before data _ _ (fun i => by
    simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt])

private def pin (word : Fin 24) (bit : Fin 32) : Fin 768 :=
  if word.val<8 then ⟨32*(7-word.val)+bit.val,by have := bit.isLt; omega⟩
  else ⟨256+32*(word.val-8)+8*(3-bit.val/8)+bit.val%8,by have := word.isLt; have := bit.isLt; omega⟩

private def ports : Lean.RArray (PortProgram.Port 768) :=
  Lean.RArray.ofFn (fun w : Fin 24 => ⟨32,pin w⟩) (by decide)

private theorem disjointLeft : before data heap := by
  intro i
  simp [heap,data,Layout.inside,Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]

private theorem disjointState : before heap state := by
  apply before_symm
  intro i
  exact disjointLeft ((Product.left 256 512).pin i)

/-- A caller may evaluate the compression directly on its local gate
array. Every intermediate pin is the same as in the relocated body. -/
def compress (work : Layout width m) : Checked m where
  body _ := work.link (ShaBlock.circuit.call data heap state (PortProgram.wire ports))
  evaluate f := (ShaBlock.circuit.localCall data heap state (PortProgram.wire ports) (work.get f)).map (work.put f)
  correct f := by
    rw [Layout.link_eq,ShaBlock.circuit.localCall_eq _ _ _ _ _ disjointLeft disjointState]

def words (f : Frame width) : ShaBlock.Inputs :=
  fun w => ⟨CandidateProbe.bits (fun i => data.get f (pin w i))⟩

theorem stateWord (f : Frame width) (i : Fin 8) :
    words f (i.castLE (by decide)) =
      ⟨(CandidateProbe.bits (state.get f)).extractLsb' (32*(7-i.val)) 32⟩ := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have bound : 32*(7-i.val)+j<256 := by have := i.isLt; omega
  rw [BitVec.getLsbD_extractLsb',show decide (j<32)=true from decide_eq_true hj,Bool.true_and,
    CandidateProbe.bits_at _ ⟨_,bound⟩]
  change (CandidateProbe.bits _).getLsbD j=_
  rw [CandidateProbe.bits_at _ ⟨j,hj⟩]
  simp [pin,state,Layout.get,Layout.inside,Product.left,Layout.slice,i.isLt]

theorem messageBit (f : Frame width) (w : Fin 16) (j : Fin 32) :
    (words f ⟨8+w.val,by have := w.isLt; omega⟩).toBitVec.getLsbD j.val =
      chunk.get f ⟨32*w.val+8*(3-j.val/8)+j.val%8,by have := w.isLt; have := j.isLt; omega⟩ := by
  rw [words,CandidateProbe.bits_at _ j]
  simp [pin,chunk,Layout.get,Layout.inside,Product.right,Layout.slice,Nat.add_assoc,show ¬8+w.val<8 by omega]

theorem compress_eq (work : Layout width m) (f : Frame m) :
    ∃ g, eval (.checked (compress work)) f=some g ∧
      CandidateProbe.bits ((work.inside state).get g)=ShaBlock.encoding (ShaBlock.compression (words (work.get f))) := by
  let a := PortProgram.assign (data.get (work.get f)) ports
  obtain ⟨u,ran,val,_⟩ := ShaBlock.call_result data heap state (PortProgram.wire ports) (work.get f) a
    disjointLeft disjointState (PortProgram.wire_eq _ _)
  have vars (w : Fin 24) : ShaBlock.value a (.var w.val) = words (work.get f) w := by
    exact congrArg UInt32.ofBitVec (PortProgram.word_at pin (by decide) w (data.get (work.get f)))
  have out := BitVec.eq_of_getLsbD_eq (w:=256) (x:=CandidateProbe.bits (state.get u))
    (y:=ShaBlock.encoding (ShaBlock.compression (words (work.get f)))) (by
      intro j hj; rw [CandidateProbe.bits_at _ ⟨j,hj⟩,val,funext vars])
  refine ⟨work.put f u,?_,?_⟩
  · change (compress work).evaluate f = _
    rw [←(compress work).correct,compress,Layout.link_eq,ran]; rfl
  · rw [Layout.inside_get,Layout.get_put,out]

private def compressedFrame (f : Frame width) : Option (Frame width) :=
  let intermediate := Thunk.mk fun _ => ShaBlock.circuit.localCall data heap state (PortProgram.wire ports) f
  let untouched := fun j => if (heap.localPin j).isSome then
    match intermediate.get with | some g => g j | none => false else f j
  let result := ShaBlock.encoding (ShaBlock.compression (words f))
  some (state.put untouched (fun j => result.getLsbD j.val))

private theorem compressedFrame_eq (f : Frame width) :
    ShaBlock.circuit.localCall data heap state (PortProgram.wire ports) f=compressedFrame f := by
  let a := PortProgram.assign (data.get f) ports
  obtain ⟨g,ran,output,kept⟩ := ShaBlock.call_result data heap state (PortProgram.wire ports) f a
    disjointLeft disjointState (PortProgram.wire_eq _ _)
  have localRun := (ShaBlock.circuit.localCall_eq data heap state (PortProgram.wire ports) f disjointLeft disjointState).symm.trans ran
  have vars (w : Fin 24) : ShaBlock.value a (.var w.val)=words f w :=
    congrArg UInt32.ofBitVec (PortProgram.word_at pin (by decide) w (data.get f))
  rw [localRun]
  unfold compressedFrame
  apply congrArg some
  funext j
  unfold Layout.put
  cases hit : state.localPin j with
  | some i =>
    rw [←state.pin_read j i hit]
    exact (output i).trans (congrArg (fun x => (ShaBlock.encoding (ShaBlock.compression x)).getLsbD i.val) (funext vars))
  | none =>
    cases temp : heap.localPin j with
    | none => simpa [temp] using kept j hit temp
    | some k => simp [temp,Thunk.get,localRun]

/-- Evaluate the 256 chaining bits once per message block. All other
pins, including gate intermediates if subsequently read, are exact. -/
private def sharedCompression (work : Layout width m) : Checked m where
  body := (compress work).body
  evaluate f := (compressedFrame (work.get f)).map (work.put f)
  correct f := ((compress work).correct f).trans (by
    change (ShaBlock.circuit.localCall data heap state (PortProgram.wire ports) _).map _=_
    rw [compressedFrame_eq])

@[csimp] private theorem compress_shared : @compress=@sharedCompression := by
  funext m work
  have same (x y : Checked m) (b : x.body=y.body) (r : x.regions=y.regions) : x=y := by
    rcases x with ⟨bx,ex,cx,rx,hx⟩;rcases y with ⟨by_,ey,cy,ry,hy⟩
    change bx=by_ at b;subst by_
    have eq : ex=ey := funext fun f => (cx f).symm.trans (cy f)
    change rx=ry at r;subst ey;subst ry;rfl
  exact same _ _ rfl rfl

def padded (wire : Nat → Fin 8 → Source n) (len block : Nat) (i : Fin 512) : Source n :=
  let pos := 64*block+i.val/8
  let j : Fin 8 := ⟨i.val%8,by omega⟩
  if pos<len then wire pos j else
    .literal (((Sha256Frame.suffix len)[pos-len]?.getD 0).toBitVec.getLsbD j.val)

/-- SHA padding is fixed once the live length has been selected. Only
the original message bits are loaded from the caller. The chaining word
layout remains in place throughout the compression loop. -/
def block (src : Layout n m) (wire : Nat → Fin 8 → Source n) (len : Nat) (work : Layout width m) (b : Nat) : Plan m :=
  (.action (src.load (work.inside chunk) (padded wire len b) (List.finRange 512)) : Plan m).seq (.checked (compress work))

def digest (src : Layout n m) (wire : Nat → Fin 8 → Source n) (len : Nat) (work : Layout width m) : Plan m :=
  let initial := (work.inside state).link (Product.constant (fun i =>
    (ShaBlock.encoding Sha256Frame.initial).getLsbD i.val))
  (Plan.action initial).seq ((List.range (SizedSha.blocks len)).foldr (fun b tail => (block src wire len work b).seq tail) (.action .skip))

def digestPin (byte : Nat) (bit : Fin 8) : Source width :=
  if h : byte<32 then .pin (state.pin ⟨8*(31-byte)+bit.val,by have := bit.isLt; omega⟩) else .literal false

theorem padded_eq (src : Frame n) (wire : Nat → Fin 8 → Source n) (xs : Bytes)
    (encoded : ∀ pos (inside : pos<xs.length) (i : Fin 8), (wire pos i).read src = xs[pos].toBitVec.getLsbD i.val)
    (block : Nat) (i : Fin 512) :
    (padded wire xs.length block i).read src =
      ((SizedSha.padded xs)[64*block+i.val/8]?.getD 0).toBitVec.getLsbD (i.val%8) := by
  by_cases fit : 64*block+i.val/8<xs.length
  · simp only [padded,fit,if_true,SizedSha.padded,List.getElem?_append_left fit,List.getElem?_eq_getElem fit,Option.getD_some]
    exact encoded _ fit _
  · simp [padded,fit,SizedSha.padded,List.getElem?_append_right (Nat.le_of_not_gt fit),Source.read]

end RegScript.NanoBase.WalkSha
