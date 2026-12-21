import RegScript.Nano.Admission.CandidateProbe

namespace RegScript.NanoBase.PinnedWord
open Std.Tactic.BVDecide CandidateProbe

/-- Gather a BVExpr's single packed argument directly from arbitrary
physical pins. Inputs may repeat or alias outputs. -/
def value (pins : Fin k → Fin n) (f : Frame n) := bits (fun i => f (pins i))

private def source (pins : Fin k → Fin n) (b : BVBit) : Source n :=
  if h : b.idx.val<k then .pin (pins ⟨b.idx.val,h⟩) else .literal false

private theorem source_eq (pins : Fin k → Fin n) (f : Frame n) (b : BVBit) :
    (source pins b).read f = BVExpr.Assignment.toAIGAssignment (.leaf ⟨value pins f⟩) b := by
  change _ = (bits (fun i => f (pins i))).getLsbD b.idx.val
  by_cases h : b.idx.val<k
  · rw [bits_at _ ⟨_,h⟩]; simp [source,h,Source.read]
  · simp [source,h,Source.read,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt h)]

def body (pins : Fin k → Fin n) (e : BVExpr w) (src : Layout n frame)
    (scratch : Layout (Circuit.wordProgram e).size frame) (out : Layout w frame) :=
  (Circuit.wordProgram e).call src scratch out (source pins)

theorem body_eq (pins : Fin k → Fin n) (e : BVExpr w) (src : Layout n frame)
    (scratch : Layout (Circuit.wordProgram e).size frame) (out : Layout w frame) (f : Frame frame)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (offOut : ∀ i, out.localPin (scratch.pin i) = none) :
    ∃ g, run (body pins e src scratch out) f = some g ∧
      bits (out.get g) = e.eval (.leaf ⟨value pins (src.get f)⟩) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  obtain ⟨g,ran,written,rest⟩ := Circuit.call_eq e src scratch out (source pins) f _ apart offOut (source_eq pins (src.get f))
  refine ⟨g,ran,?_,rest⟩
  exact BitVec.eq_of_getLsbD_eq fun i hi => (bits_at _ ⟨i,hi⟩).trans (written ⟨i,hi⟩)

end RegScript.NanoBase.PinnedWord
