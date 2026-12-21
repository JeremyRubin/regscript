import RegScript.Nano.Signature.Template
import RegScript.Nano.Program.PortProgram

namespace RegScript.NanoBase.SignatureFrame
open Std.Tactic.BVDecide CandidateProbe ShaMessage SignatureTemplate TransactionFields

/-- The transaction, authenticated leaf, annex and site alias live
caller pins. Only lengths and field addresses enter the circuit. -/
structure Ports (s : Shape) (annex : Option Nat) (n : Nat) where
  raw : Layout (total s*8) n
  leaf : Fin 32 → BytePins n
  annexByte : Fin (annex.getD 0) → BytePins n
  site : Fin 4 → BytePins n

def part (p : Ports s ann n) : Part s → List (BytePins n)
  | .tx k => List.ofFn fun i j => p.raw.pin (pin s k i j)
  | .leaf => List.ofFn p.leaf
  | .annex => List.ofFn p.annexByte
  | .site => List.ofFn p.site

def lanes (field : α → List (BytePins n)) : Preimage.Plan α → List (BytePins n)
  | .field k => field k
  | .literal _ => []
  | .append x y => lanes field x ++ lanes field y
  | .hash x => lanes field x

def tree (xs : List (BytePins n)) : Lean.RArray (PortProgram.Port n) :=
  if h : 0<xs.length then Lean.RArray.ofFn (fun i => ⟨8,xs[i]⟩) h
  else .leaf ⟨0,Fin.elim0⟩

private theorem inputs_eq (field : α → List (BytePins n)) (f : Frame n) (v : Preimage.Plan α) :
    Preimage.inputs (material (fun k => (field k).map (octet f)) v) = (lanes field v).map (octet f) := by
  induction v <;> simp_all [Preimage.inputs,material,lanes]

private theorem layout_eq (field : α → List (BytePins n)) (f : Frame n) (v : Preimage.Plan α) :
    Preimage.layout (material (fun k => (field k).map (octet f)) v) = material (fun k => (field k).length) v := by
  induction v <;> simp_all [Preimage.layout,material]

private theorem symbolic_eq (xs : List (BytePins n)) (f : Frame n) :
    (symbolic xs.length).map (byte (PortProgram.assign f (tree xs))) = xs.map (octet f) := by
  apply List.ext_getElem
  · simp [symbolic]
  · intro i hx hy
    have hi : i<xs.length := by simpa using hy
    have nz : 0<xs.length := by omega
    simp only [symbolic,List.getElem_map,List.getElem_ofFn,byte,tree,dif_pos nz]
    exact congrArg UInt8.ofBitVec (PortProgram.word_at (fun (j : Fin xs.length) => xs[j]) nz ⟨i,hi⟩ f)

def expr (p : Ports s ann n) (v : Form s) : BVExpr 256 :=
  let xs := lanes (part p) v
  let bytes := Preimage.wires (material (fun k => (part p k).length) v) (symbolic xs.length)
  .extract 0 256 (ByteOutput.pack (digestExpr bytes))

theorem expr_eq (p : Ports s ann n) (v : Form s) (f : Frame n) :
    ByteOutput.read 32 ((expr p v).eval (PortProgram.assign f (tree (lanes (part p) v)))) =
      Hash.sha256 (eval (fun k => (part p k).map (octet f)) v) := by
  let field := part p
  let xs := lanes field v
  let a := PortProgram.assign f (tree xs)
  let msg := material (fun k => (field k).map (octet f)) v
  have inputs : (symbolic xs.length).map (byte a)=Preimage.inputs msg++[] := by
    rw [List.append_nil,inputs_eq]; exact symbolic_eq xs f
  have result := Preimage.wires_eq msg (symbolic xs.length) a [] inputs
  rw [layout_eq] at result
  unfold expr
  rw [packed 32 _ _ (digestExpr_length _),digestExpr_eq,result]
  rfl

def body (p : Ports s ann n) (v : Form s) (src : Layout n m)
    (work : Layout (Circuit.wordProgram (expr p v)).size m) (out : Layout 256 m) : Body m :=
  (Circuit.wordProgram (expr p v)).call src work out (PortProgram.wire (tree (lanes (part p) v)))

theorem body_eq (p : Ports s ann n) (v : Form s) (src : Layout n m)
    (work : Layout (Circuit.wordProgram (expr p v)).size m) (out : Layout 256 m) (f : Frame m)
    (apart : ∀ i,work.localPin (src.pin i)=none) (separate : ∀ i,out.localPin (work.pin i)=none) :
    ∃ g, run (body p v src work out) f=some g ∧ ByteOutput.read 32 (bits (out.get g))=
      Hash.sha256 (eval (fun k => (part p k).map (octet (src.get f))) v) ∧
      ∀ j,out.localPin j=none → work.localPin j=none → g j=f j := by
  let ports := tree (lanes (part p) v)
  obtain ⟨g,ran,value,rest⟩ := Circuit.call_eq (expr p v) src work out _ f (PortProgram.assign (src.get f) ports)
    apart separate (PortProgram.wire_eq ports (src.get f))
  refine ⟨g,ran,?_,rest⟩
  have h : bits (out.get g)=(expr p v).eval (PortProgram.assign (src.get f) ports) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bits_at _ ⟨i,hi⟩]; exact value ⟨i,hi⟩
  rw [h]; exact expr_eq ..

theorem tx_eq (tx : Host.Tx) (idx : UInt32) (p : Ports (shape tx) ann n) (f : Frame n)
    (raw : p.raw.get f=encode tx idx) (k : Key (shape tx)) :
    (part p (.tx k)).map (octet f)=data tx idx k := by
  apply List.ext_getElem
  · simp [part,field_width]
  · intro i _ hi
    have pos : i<width (shape tx) k := (field_width tx idx k) ▸ hi
    simp only [part,List.getElem_map,List.getElem_ofFn]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [octet_at _ _ ⟨j,hj⟩]
    exact (congrFun raw (pin _ k ⟨i,pos⟩ ⟨j,hj⟩)).trans (pin_eq tx idx k _ _)

end RegScript.NanoBase.SignatureFrame
