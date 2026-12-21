import RegScript.Nano.Hashing.HashWorkspace
import RegScript.Nano.Transaction.Trace

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame PresentedExecution TapeRefinement MeterViews WalkHashOps

private abbrev cs := RawSpend.cells

theorem hashRetained (s : PresentedFrame.Shape) (extra : Nat) {f g : Frame (M s extra)}
    (paid : Stable s 64 cs (workspace extra) f g) : (hashArea s extra).get g=(hashArea s extra).get f := by
  let w := workspace extra
  have ledger : before (PresentedWalk.counters s 64 cs w) (hashArea s extra) := fun j => hashStore s extra ((StoreFrame.counters 64 cs).pin j)
  have work := hashOutside s extra _ (before_symm _ _ (PresentedWalk.extension_meter s 64 cs w))
  exact MeterViews.view paid _ (before_symm _ _ ledger) (before_symm _ _ work)

theorem hashPosition (s : PresentedFrame.Shape) (extra : Nat) (f g : Frame (M s extra))
    (off : ∀ j,(hashArea s extra).localPin j=none → g j=f j)
    (pos : Positioned (ports s extra) o pc len os f) : Positioned (ports s extra) o pc len os g := by
  let w := workspace extra
  let p := ports s extra
  have ctl (j n : Nat) (h : j+n≤162+8*RoutineDepth.repeatLimit) :
      (PresentedWalk.controlField s 64 cs w j n h).get g=(PresentedWalk.controlField s 64 cs w j n h).get f :=
    funext fun k => off _ (hashOutside s extra _ (PresentedWalk.controlField_extension s 64 cs w j n h) k)
  have flag : g p.ordinalPresent=f p.ordinalPresent :=
    off _ (hashStore s extra (StoreFrame.ordinalPresent 64 cs))
  have ord : p.ordinal.get g=p.ordinal.get f := funext fun k => off _ (hashStore s extra (StoreFrame.ordinal 64 cs k))
  exact ⟨(ctl 64 32 (by decide)).trans pos.base,(ctl 0 32 (by decide)).trans pos.cursor,
    (ctl 32 32 (by decide)).trans pos.endPos,by change (if g p.ordinalPresent then some (CandidateProbe.bits (p.ordinal.get g)).toNat else none)=_;rw [flag,ord];exact pos.ordinal⟩

theorem hashSubPosition (s : PresentedFrame.Shape) (extra : Nat) (r : Layout k WalkHashOps.width)
    (f g : Frame (M s extra)) (keep : ∀ j,((hashArea s extra).inside r).localPin j=none → g j=f j)
    (pos : Positioned (ports s extra) o pc len os f) : Positioned (ports s extra) o pc len os g := by
  apply hashPosition s extra f g _ pos
  intro j off
  exact keep j (by change ((hashArea s extra).localPin j).bind r.localPin=none;rw [off];rfl)

end RegScript.NanoBase.MountedTrace
