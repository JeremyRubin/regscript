import RegScript.Nano.Batch.Regions
import RegScript.Nano.Batch.Scope
import RegScript.Nano.Mounted.Condition

namespace RegScript.NanoBase.WalkBatch
open PresentedWalk OperandFrame CursorState TapeWalk

private abbrev visit (s : PresentedFrame.Shape) (bs cs w : Nat) := visitOrdinal (batch s bs cs w)

private theorem within (s : PresentedFrame.Shape) (bs cs w : Nat) (l : Layout k (size s bs cs w))
    (off : before (batch s bs cs w) l) : before (visit s bs cs w) l := by
  let data := Product.left (56+255*32) (64+(33+BatchAge.width))
  let byte : Layout 8 (56+255*32) := Layout.slice 48 (by decide)
  exact fun i => off (data.pin (byte.pin i))

theorem visitField (s : PresentedFrame.Shape) (bs cs w off k : Nat) (bound : off+k≤162+8*RoutineDepth.repeatLimit) :
    before (visit s bs cs w) (controlField s bs cs w off k bound) :=
  within s bs cs w _ (before_symm _ _ (fieldFree s bs cs w off k bound))

theorem visitStore (s : PresentedFrame.Shape) (bs cs w : Nat) : before (visit s bs cs w) (store s bs cs w) :=
  within s bs cs w _ (before_symm _ _ (storeFree s bs cs w))

theorem visitMeter (s : PresentedFrame.Shape) (bs cs w : Nat) :
    before (visit s bs cs w) (counters s bs cs w) ∧ before (visit s bs cs w) (meter s bs cs w) :=
  ⟨outside_embedding (store s bs cs w) _ _ (visitStore s bs cs w),within s bs cs w _ (meterFree s bs cs w)⟩

theorem visitCondition (s : PresentedFrame.Shape) (bs cs w : Nat) : ConditionLoad.Free s bs cs w (visit s bs cs w) :=
  ⟨visitStore s bs cs w,within s bs cs w _ (conditionFree s bs cs w),visitField s bs cs w 160 1 (by decide)⟩

theorem visitCursor (s : PresentedFrame.Shape) (bs cs w : Nat) : Free (pins s bs cs w) (visit s bs cs w) := by
  refine ⟨words_all _ _ (visitField s bs cs w 64 32 _) (visitField s bs cs w 0 32 _) (visitField s bs cs w 32 32 _),
    outside_embedding (store s bs cs w) _ _ (visitStore s bs cs w),?_⟩
  intro j eq
  have off := visitStore s bs cs w j
  change (visit s bs cs w).pin j=(store s bs cs w).pin (StoreFrame.ordinalPresent bs cs) at eq
  rw [eq,(store s bs cs w).read_pin] at off
  contradiction

end RegScript.NanoBase.WalkBatch
