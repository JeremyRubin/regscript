import RegScript.NanoPinnedWord
import RegScript.NanoOperandStore

namespace RegScript.NanoBase.BatchAge
open Std.Tactic.BVDecide

/-- The low word contains the previous uint32 bank age. The high word
contains a canonical unsigned zigzag delta assembled from the program. -/
def expression : BVExpr 33 :=
  let x : BVExpr 64 := .var 0
  let old : BVExpr 33 := .append (.const 0#1) (.extract 0 32 x) rfl
  let half : BVExpr 33 := .append (.const 0#2) (.extract 33 31 x) rfl
  let sign : BVExpr 33 := .append (.const 0#32) (.extract 32 1 x) rfl
  let mask : BVExpr 33 := .bin (.un .not sign) .add (.const 1)
  .bin old .add (.bin half .xor mask)

private def expected (x : BitVec 64) : BitVec 33 :=
  let old := (x.extractLsb' 0 32).setWidth 33
  let half := (x.extractLsb' 33 31).setWidth 33
  if x.getLsbD 32 then old-half-1 else old+half

theorem expression_eq (x : BitVec 64) : expression.eval (.leaf ⟨x⟩) = expected x := by
  simp only [expression,BVExpr.eval_bin,BVExpr.eval_un,BVExpr.eval_append,BVExpr.eval_extract,
    BVExpr.eval_const,BVBinOp.eval_add,BVBinOp.eval_xor,BVUnOp.eval_not]
  rw [show (BVExpr.var (w := 64) 0).eval (.leaf ⟨x⟩) = x from rfl]
  unfold expected
  bv_decide

def width := (Circuit.wordProgram expression).size

def body (src : Layout 64 m) (work : Layout width m) (dst : Layout 33 m) : Body m :=
  PinnedWord.body id expression src work dst

theorem body_eq (src : Layout 64 m) (work : Layout width m) (dst : Layout 33 m) (f : Frame m)
    (away : OperandFrame.before src work) (out : OperandFrame.before work dst) :
    ∃ g, run (body src work dst) f = some g ∧
      CandidateProbe.bits (dst.get g) = expected (CandidateProbe.bits (src.get f)) ∧
      ∀ i, dst.localPin i=none → work.localPin i=none → g i=f i := by
  obtain ⟨g,ran,val,keep⟩ := PinnedWord.body_eq id expression src work dst f away out
  exact ⟨g,ran,val.trans (expression_eq _),keep⟩

end RegScript.NanoBase.BatchAge
