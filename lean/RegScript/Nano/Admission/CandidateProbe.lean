import RegScript.Nano.Admission.Candidate
import RegScript.Nano.Control.Call

namespace RegScript.NanoBase.CandidateProbe
open Std.Tactic.BVDecide ShaMessage CompiledMerkle

abbrev BytePins (n : Nat) := Fin 8 → Fin n

def bits (f : Frame n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

theorem bits_at (f : Frame n) (i : Fin n) : (bits f).getLsbD i.val = f i := by
  simp only [bits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some]

def octet (f : Frame n) (pins : BytePins n) : UInt8 := ⟨bits (fun i => f (pins i))⟩
theorem octet_at (f : Frame n) (pins : BytePins n) (i : Fin 8) :
    (octet f pins).toBitVec.getLsbD i.val = f (pins i) := bits_at ..

def fixed (slots : Nat) (base n : Nat) : List ByteExpr :=
  List.ofFn fun i : Fin n => .extract (8*(base+i.val)) 8 (.var 0 : BVExpr (8*slots))

private def lane (ports : List (BytePins n)) (i : Fin (8*ports.length)) : Fin n :=
  (ports[i.val/8]'(by have := i.isLt; omega)) ⟨i.val%8,by omega⟩

def assign (ports : List (BytePins n)) (f : Frame n) : BVExpr.Assignment :=
  .leaf ⟨bits (fun i => f (lane ports i))⟩

theorem assign_bit (ports : List (BytePins n)) (f : Frame n) (i : Fin ports.length) (j : Fin 8) :
    ((BVExpr.var 0 : BVExpr (8*ports.length)).eval (assign ports f)).getLsbD (8*i.val+j.val) = f (ports[i.val] j) := by
  simp only [assign,BVExpr.eval_var,BVExpr.Assignment.get,Lean.RArray.get,BitVec.setWidth_eq]
  have at_ : 8*i.val+j.val < 8*ports.length := by have := i.isLt; have := j.isLt; omega
  rw [bits_at _ ⟨_,at_⟩]
  have idx : (⟨(8*i.val+j.val)/8,by omega⟩ : Fin ports.length) = i := by
    apply Fin.ext; change (8*i.val+j.val)/8=i.val; have := j.isLt; omega
  have sub : (⟨(8*i.val+j.val)%8,by omega⟩ : Fin 8) = j := by
    apply Fin.ext; change (8*i.val+j.val)%8=j.val; have := j.isLt; omega
  change f (ports[(⟨(8*i.val+j.val)/8,by omega⟩ : Fin ports.length).val] ⟨(8*i.val+j.val)%8,by omega⟩) = _
  let read := fun (x : Fin ports.length) (y : Fin 8) => f (ports[x.val] y)
  exact (congrArg (fun x => read x _) idx).trans (congrArg (read i) sub)

theorem fixed_eq (ports : List (BytePins n)) (f : Frame n) (base count : Nat) (span : base+count ≤ ports.length) :
    ((fixed ports.length base count).map (byte (assign ports f))) =
      ((ports.drop base).take count).map (octet f) := by
  apply List.ext_getElem
  · simp [fixed]; omega
  · intro i hx hy
    have ic : i < count := by simpa [fixed] using hx
    have pos : base+i < ports.length := by omega
    simp only [fixed,List.getElem_map,List.getElem_ofFn,List.getElem_take,List.getElem_drop]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [byte,assign,BVExpr.eval_extract,BVExpr.eval_var,BVExpr.Assignment.get,Lean.RArray.get,BitVec.setWidth_eq]
    rw [BitVec.getLsbD_extractLsb',show decide (j<8) = true from decide_eq_true hj,Bool.true_and]
    have fits : 8*(base+i)+j < 8*ports.length := by omega
    rw [bits_at _ ⟨_,fits⟩,octet_at f _ ⟨j,hj⟩]
    simp only [lane, show (8*(base+i)+j)%8=j by omega]
    apply congrArg (fun z : Fin ports.length => f (ports[z.val] ⟨j,hj⟩)) (a₁ := ⟨(8*(base+i)+j)/8,by omega⟩) (a₂ := ⟨base+i,pos⟩)
    apply Fin.ext; change (8*(base+i)+j)/8=base+i; omega

private def bytes (n m k : Nat) :=
  let l := leaf (fixed (n+m+k) 0 n)
  let p := fixed (n+m+k) n m
  let s := fixed (n+m+k) (n+m) k
  let match_ := equal s (literal 0x52 :: literal 0x20 :: root p l)
  mux match_ (literal 1) (literal 0) :: l

def expr (n m k : Nat) : BVExpr 264 := .extract 0 264 (ByteOutput.pack (bytes n m k))

theorem packed (n : Nat) (xs : List ByteExpr) (a : BVExpr.Assignment) (fit : xs.length=n) :
    ByteOutput.read n ((BVExpr.extract 0 (8*n) (ByteOutput.pack xs)).eval a) = xs.map (byte a) := by
  subst n
  simpa only [BVExpr.eval_extract,BitVec.extractLsb'_eq_self] using ByteOutput.read_eq xs a

def result (program path script : Bytes) : Bytes :=
  (if committed program path script then 1 else 0) :: Candidate.tapLeaf program

theorem expr_eq (program path script : List (BytePins n)) (f : Frame n) :
    ByteOutput.read 33 ((expr program.length path.length script.length).eval (assign (program++path++script) f)) =
      result (program.map (octet f)) (path.map (octet f)) (script.map (octet f)) := by
  let ports := program++path++script
  let a := assign ports f
  let n := program.length
  let m := path.length
  let k := script.length
  have length : ports.length = n+m+k := by simp [ports,n,m,k,Nat.add_assoc]
  have sourceP : (fixed (n+m+k) 0 n).map (byte a) = program.map (octet f) := by
    rw [←length,fixed_eq]; simp [ports,n]; omega
  have sourceM : (fixed (n+m+k) n m).map (byte a) = path.map (octet f) := by
    rw [←length,fixed_eq]
    · simp [ports,n,m,List.append_assoc]
    · omega
  have sourceS : (fixed (n+m+k) (n+m) k).map (byte a) = script.map (octet f) := by
    rw [←length,fixed_eq]
    · have dropped : ports.drop (n+m) = script := by
        change ((program++path)++script).drop (program.length+path.length) = _
        rw [←List.length_append,List.drop_left]
      rw [dropped]; simp [k]
    · omega
  have leafSize : (leaf (fixed (n+m+k) 0 n)).length=32 := by
    simpa [Host.tagged] using congrArg List.length (leaf_eq a (fixed (n+m+k) 0 n))
  change ByteOutput.read 33 ((BVExpr.extract 0 (8*33) (ByteOutput.pack (bytes n m k))).eval a) = _
  rw [packed _ _ _ (by simp [bytes,leafSize])]
  simp only [bytes,List.map_cons,mux_eq,equal_eq,root_eq,leaf_eq,sourceS,sourceM,sourceP]
  rfl

def wire (ports : List (BytePins n)) (atom : BVBit) : Source n :=
  if ok : atom.idx.val < 8*ports.length then .pin (lane ports ⟨atom.idx.val,ok⟩) else .literal false

theorem wire_eq (ports : List (BytePins n)) (f : Frame n) (atom : BVBit) :
    (wire ports atom).read f = (assign ports f).toAIGAssignment atom := by
  change _ = (bits (fun i => f (lane ports i))).getLsbD atom.idx.val
  by_cases ok : atom.idx.val < 8*ports.length
  · rw [bits_at _ ⟨_,ok⟩]; simp [wire,ok,Source.read]
  · simp [wire,ok,Source.read,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt ok)]

def call (e : BVExpr 264) (ports : List (BytePins n)) (src : Layout n frame)
    (scratch : Layout (Circuit.wordProgram e).size frame) (out : Layout 264 frame) : Body frame :=
  (Circuit.wordProgram e).call src scratch out (wire ports)

def body (program path script : List (BytePins n)) (src : Layout n frame)
    (scratch : Layout (Circuit.wordProgram (expr program.length path.length script.length)).size frame)
    (out : Layout 264 frame) : Body frame :=
  call (expr program.length path.length script.length) (program++path++script) src scratch out

def observe (out : Layout 264 frame) (f : Frame frame) : Bytes := ByteOutput.read 33 (bits (out.get f))

theorem observe_at (out : Layout 264 frame) (f : Frame frame) (i : Fin 33) (j : Fin 8) :
    ((observe out f)[i.val]!).toBitVec.getLsbD j.val = out.get f ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩ := by
  have hi : i.val < (observe out f).length := by simp [observe,ByteOutput.read]
  rw [getElem!_pos (observe out f) i.val hi]
  simp only [observe,ByteOutput.read,List.getElem_ofFn,UInt8.toBitVec_ofBitVec,BitVec.getLsbD_extractLsb',j.isLt,decide_true,Bool.true_and]
  exact bits_at (out.get f) ⟨_,by have := i.isLt; have := j.isLt; omega⟩

theorem tag_eq (out : Layout 264 frame) (f : Frame frame) (p path s : Bytes)
    (done_ : observe out f = result p path s) : f (out.pin 0) = committed p path s := by
  have fact := observe_at out f 0 0
  rw [done_] at fact
  change f (out.pin 0) = _
  cases h : committed p path s <;> simpa [result,h,Layout.get] using fact.symm

theorem call_eq (e : BVExpr 264) (ports : List (BytePins n)) (src : Layout n frame)
    (scratch : Layout (Circuit.wordProgram e).size frame) (out : Layout 264 frame) (f : Frame frame)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (separate : ∀ i, out.localPin (scratch.pin i) = none) :
    ∃ g, run (call e ports src scratch out) f = some g ∧ observe out g =
      ByteOutput.read 33 (e.eval (assign ports (src.get f))) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  let a := assign ports (src.get f)
  obtain ⟨g,ran,written,rest⟩ := Circuit.call_eq e src scratch out _ f a apart separate (wire_eq _ _)
  refine ⟨g,ran,?_,rest⟩
  have val : bits (out.get g) = e.eval a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bits_at _ ⟨i,hi⟩]
    exact written ⟨i,hi⟩
  rw [observe,val]

theorem body_eq (program path script : List (BytePins n)) (src : Layout n frame)
    (scratch : Layout (Circuit.wordProgram (expr program.length path.length script.length)).size frame)
    (out : Layout 264 frame) (f : Frame frame) (apart : ∀ i, scratch.localPin (src.pin i) = none)
    (separate : ∀ i, out.localPin (scratch.pin i) = none) :
    ∃ g, run (body program path script src scratch out) f = some g ∧ observe out g =
      result (program.map (octet (src.get f))) (path.map (octet (src.get f))) (script.map (octet (src.get f))) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  obtain ⟨g,ran,val,rest⟩ := call_eq _ (program++path++script) src scratch out f apart separate
  exact ⟨g,ran,val.trans (expr_eq program path script (src.get f)),rest⟩

end RegScript.NanoBase.CandidateProbe
