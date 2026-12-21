import RegScript.Nano.Admission.CandidateProbe

namespace RegScript.NanoBase.PortProgram
open Std.Tactic.BVDecide CandidateProbe

/-- The variable assignment used while bit-blasting is a wiring diagram.
Each leaf gathers a typed input from arbitrary pins in its caller. -/
structure Port (n : Nat) where
  width : Nat
  bit : Fin width → Fin n

private def portValue (f : Frame n) (p : Port n) : BVExpr.PackedBitVec := ⟨bits fun j => f (p.bit j)⟩

def assign (f : Frame n) : Lean.RArray (Port n) → BVExpr.Assignment
  | .leaf p => .leaf (portValue f p)
  | .branch k l r => .branch k (assign f l) (assign f r)

private theorem get_assign (ps : Lean.RArray (Port n)) (f : Frame n) (i : Nat) :
    (assign f ps).getImpl i = portValue f (ps.getImpl i) := by
  induction ps with
  | leaf p => rfl
  | branch k l r hl hr => by_cases h : i < k <;> simp [assign,Lean.RArray.getImpl,h,hl,hr]

def wire (ps : Lean.RArray (Port n)) (b : BVBit) : Source n :=
  let p := ps.getImpl b.var
  if h : b.idx.val < p.width then .pin (p.bit ⟨_,h⟩) else .literal false

theorem wire_eq (ps : Lean.RArray (Port n)) (f : Frame n) (b : BVBit) :
    (wire ps b).read f = (assign f ps).toAIGAssignment b := by
  rw [BVExpr.Assignment.toAIGAssignment_apply,BVExpr.Assignment.get,Lean.RArray.get_eq_getImpl,get_assign,portValue]
  by_cases h : b.idx.val < (ps.getImpl b.var).width
  · rw [bits_at _ ⟨_,h⟩]; simp [wire,h,Source.read]
  · simp [wire,h,Source.read,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt h)]

theorem word_at (p : Fin k → Fin w → Fin n) (nonempty : 0<k) (i : Fin k) (f : Frame n) :
    (BVExpr.var i.val : BVExpr w).eval (assign f (Lean.RArray.ofFn (fun j => (⟨w,p j⟩ : Port n)) nonempty)) =
      bits (fun j => f (p i j)) := by
  rw [BVExpr.eval_var,BVExpr.Assignment.get,Lean.RArray.get_eq_getImpl,get_assign,←Lean.RArray.get_eq_getImpl,
    Lean.RArray.get_ofFn _ nonempty i]
  simp [portValue]

end RegScript.NanoBase.PortProgram
