import RegScript.Nano.Batch.Program
import RegScript.Nano.Mounted.Batch
import RegScript.Nano.Meter.MeterViews

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkBatch
open OperandFrame PresentedWalk

private theorem left (a : Layout n m) (b : Layout k m) (inner : Layout t n) (apart : before a b) : before (a.inside inner) b :=
  fun i => apart (inner.pin i)

private theorem right (a : Layout n m) (b : Layout k m) (inner : Layout t k) (apart : before a b) : before a (b.inside inner) :=
  outside_embedding b inner a apart

private theorem splitLR (parent : Layout (a+b) m) :
    before (parent.inside (Product.left a b)) (parent.inside (Product.right a b)) := by
  apply embedding_before
  intro i; simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]

private theorem splitRL (parent : Layout (a+b) m) :
    before (parent.inside (Product.right a b)) (parent.inside (Product.left a b)) :=
  before_symm _ _ (splitLR parent)

abbrev batch (s : PresentedFrame.Shape) (bs cs w : Nat) := (batchPorts s bs cs w).scratch

theorem storeFree (s : PresentedFrame.Shape) (bs cs w : Nat) : before (store s bs cs w) (batch s bs cs w) := by
  apply left;apply left;apply left
  apply right;apply right
  apply splitRL

theorem meterFree (s : PresentedFrame.Shape) (bs cs w : Nat) : before (batch s bs cs w) (meter s bs cs w) := by
  apply right;apply splitRL

theorem conditionFree (s : PresentedFrame.Shape) (bs cs w : Nat) : before (batch s bs cs w) (test s bs cs w) := by
  apply right;apply splitRL

theorem extensionFree (s : PresentedFrame.Shape) (bs cs w : Nat) : before (batch s bs cs w) (extension s bs cs w) := by
  apply left;apply left
  apply right;apply splitLR

theorem arithmeticFree (s : PresentedFrame.Shape) (bs cs w : Nat) : before (batch s bs cs w) (arithmetic s bs cs w) := by
  apply left;apply left
  apply right;apply splitLR

theorem rowWorkFree (s : PresentedFrame.Shape) (bs cs w : Nat) : before (batch s bs cs w) (rowWork s bs cs w) := by
  apply left;apply splitLR

theorem fieldFree (s : PresentedFrame.Shape) (bs cs w off k : Nat) (bound : off+k≤162+8*RoutineDepth.repeatLimit) :
    before (controlField s bs cs w off k bound) (batch s bs cs w) := by
  apply left;apply right;apply right;apply right
  apply splitLR

set_option allowUnsafeReducibility true in
attribute [local irreducible] StoreFrame.size MeteredCall.Size PresentedScan.size

theorem meterViews (s : PresentedFrame.Shape) (bs cs w : Nat) (f g : Frame (size s bs cs w))
    (fixed : MeterViews.Stable s bs cs w f g) :
    let p := batchPorts s bs cs w
    (∀ r:Register,r.read p g=r.read p f) ∧ ∀ c:BankCell bs cs,(c.row p).get g=(c.row p).get f := by
  let p := batchPorts s bs cs w
  constructor
  · intro r
    apply congrArg (fun v => (CandidateProbe.bits v).toNat)
    apply MeterViews.view fixed (r.slot p)
    · exact outside_embedding (store s bs cs w) _ _ (r.storeFree p (storeFree s bs cs w))
    · apply left;apply left;exact meterFree s bs cs w
  · intro c
    rw [BankCell.row,Layout.inside_get,Layout.inside_get]
    funext j
    let slots := (StoreFrame.bank c.bank cs).slots c.age
    simp only [Layout.get] at *
    apply MeterViews.storeBit (s:=s) (bs:=bs) (cs:=cs) (w:=w) fixed (slots.pin j)
    cases z : (StoreFrame.counters bs cs).localPin (slots.pin j) with
    | none => rfl
    | some bit =>
      have equal := (StoreFrame.counters bs cs).pin_read _ _ z
      have nocopy := (StoreFrame.counter_free c.bank cs ⟨bit.val,by have := bit.isLt;omega⟩).2.2 c.age
      change slots.localPin _=none at nocopy
      rw [StoreFrame.counterResult_pin,equal,slots.read_pin] at nocopy
      contradiction

end RegScript.NanoBase.WalkBatch
