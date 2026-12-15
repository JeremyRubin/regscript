import RegScript.NanoOperandPair
import RegScript.NanoValueALU
import RegScript.NanoOperandWrite

namespace RegScript.NanoBase.OperandFrame
open Std.Tactic.BVDecide CandidateProbe

/-- The variable assignment used while bit-blasting is a wiring diagram.
Its leaves can read the caller's instruction or either transfer row. -/
private structure Port (n : Nat) where
  width : Nat
  bit : Fin width → Fin n

private def portValue (f : Frame n) (p : Port n) : BVExpr.PackedBitVec := ⟨bits fun j => f (p.bit j)⟩

private def assign (f : Frame n) : Lean.RArray (Port n) → BVExpr.Assignment
  | .leaf p => .leaf (portValue f p)
  | .branch k l r => .branch k (assign f l) (assign f r)

private theorem get_assign (ps : Lean.RArray (Port n)) (f : Frame n) (i : Nat) :
    (assign f ps).getImpl i = portValue f (ps.getImpl i) := by
  induction ps with
  | leaf p => rfl
  | branch k l r hl hr => by_cases h : i < k <;> simp [assign,Lean.RArray.getImpl,h,hl,hr]

private def wire (ps : Lean.RArray (Port n)) (b : BVBit) : Source n :=
  let p := ps.getImpl b.var
  if h : b.idx.val < p.width then .pin (p.bit ⟨_,h⟩) else .literal false

private theorem wire_eq (ps : Lean.RArray (Port n)) (f : Frame n) (b : BVBit) :
    (wire ps b).read f = (assign f ps).toAIGAssignment b := by
  rw [BVExpr.Assignment.toAIGAssignment_apply,BVExpr.Assignment.get,Lean.RArray.get_eq_getImpl,get_assign,portValue]
  by_cases h : b.idx.val < (ps.getImpl b.var).width
  · rw [bits_at _ ⟨_,h⟩]; simp [wire,h,Source.read]
  · simp [wire,h,Source.read,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt h)]

structure ALUPins (n : Nat) where
  op : BytePins n
  sx : BytePins n
  sy : BytePins n
  x : RowPins n
  y : RowPins n

private def ports (p : ALUPins n) : Lean.RArray (Port n) :=
  .branch 3 (.branch 2 (.branch 1 (.leaf ⟨8,p.op⟩) (.leaf ⟨8,p.sx⟩)) (.leaf ⟨8,p.sy⟩))
    (.branch 4 (.leaf ⟨Width,p.x⟩) (.leaf ⟨Width,p.y⟩))

abbrev PacketWidth := 1+(1+(Width+Width))
private def expression (nx ny : Nat) :=
  ValueALU.instruction nx ny (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

def compute (nx ny : Nat) (p : ALUPins n) (src : Layout n frame)
    (scratch : Layout (ValueALU.circuit nx ny).size frame) (out : Layout PacketWidth frame) : Body frame :=
  (ValueALU.circuit nx ny).call src scratch out (wire (ports p))

def row (f : Frame n) (r : RowPins n) := ValueProgram.read (bits fun i => f (r i))

theorem compute_eq (nx ny : Nat) (p : ALUPins n) (src : Layout n frame)
    (scratch : Layout (ValueALU.circuit nx ny).size frame) (out : Layout PacketWidth frame)
    (f : Frame frame) (hx : (row (src.get f) p.x).length ≤ nx) (hy : (row (src.get f) p.y).length ≤ ny)
    (apart : before src scratch) (off : before scratch out) :
    ∃ g, run (compute nx ny p src scratch out) f = some g ∧
      ValueALU.packet (bits (out.get g)) = ValueALU.reference
        (octet (src.get f) p.op) (octet (src.get f) p.sx) (octet (src.get f) p.sy)
        (row (src.get f) p.x) (row (src.get f) p.y) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  let a := assign (src.get f) (ports p)
  obtain ⟨g,ran,observed,rest⟩ := Circuit.call_eq (expression nx ny) src scratch out
    (wire (ports p)) f a apart off (wire_eq _ _)
  refine ⟨g,ran,?_,rest⟩
  have eq : bits (out.get g) = (expression nx ny).eval a := by
    exact BitVec.eq_of_getLsbD_eq fun i hi => (bits_at _ ⟨i,hi⟩).trans (observed ⟨i,hi⟩)
  rw [eq]
  exact ValueALU.instruction_eq nx ny (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) a hx hy

end RegScript.NanoBase.OperandFrame
