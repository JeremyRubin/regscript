import RegScript.Nano.Hashing.HashRound
import RegScript.Nano.Storage.BorrowedRegions
import RegScript.Nano.Mounted.Operand
import RegScript.Nano.Hashing.HashCharge

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RegScript.NanoBase.MountedTrace
open OperandFrame PresentedExecution CandidateProbe MeterViews TapeRefinement ControlBranch

private abbrev cs := RawSpend.cells
def hashArea (s : PresentedFrame.Shape) (extra : Nat) : Layout WalkHashOps.width (M s extra) := hashWork s cs extra

private theorem down (whole : Layout a m) (sub : Layout b a) (l : Layout k m) (off : before l whole) :
    before l (whole.inside sub) := outside_embedding whole sub l off

theorem hashOutside (s : PresentedFrame.Shape) (extra : Nat) (l : Layout k (M s extra))
    (off : before l (PresentedWalk.extension s 64 cs (workspace extra))) : before l (hashArea s extra) := by
  apply down;apply down;apply down;exact off

theorem hashContext (s : PresentedFrame.Shape) (extra : Nat) :
    before (extension s cs extra) (hashArea s extra) := by
  apply down;apply down;apply embedding_before;apply before_symm
  intro j;simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt]

theorem hashStore (s : PresentedFrame.Shape) (extra : Nat) : before (MountedSeed.store s extra) (hashArea s extra) :=
  hashOutside s extra _ (before_symm _ _ (PresentedWalk.extension_store s 64 cs (workspace extra)))

set_option allowUnsafeReducibility true in
attribute [local irreducible] StoreFrame.size RawSpend.cells PresentedScan.size hashArea MeteredCall.Size

theorem hashState (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f g : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (keep : ∀ j,(hashArea s extra).localPin j=none → g j=f j) : holds i refs os g st := by
  let w := workspace extra
  have read {k} (p : Layout k (M s extra)) (off : before p (hashArea s extra)) : p.get g=p.get f := funext fun j => keep _ (off j)
  have kept := read _ (hashStore s extra)
  have lanes := congrArg (StoreFrame.counters 64 cs).get kept
  exact stateEffect s extra i refs os f g st st old (kept.symm ▸ old.1.ages) rfl
    (kept.symm ▸ old.1.values) old.1.fits (lanes.trans old.1.counters) old.1.room rfl
    (read _ (hashOutside s extra _ (PresentedWalk.scanned_extension s 64 cs w)))
    ((read _ (hashContext s extra)).symm ▸ old.1.context)
    (fun j n b => read _ (hashOutside s extra _ (PresentedWalk.controlField_extension s 64 cs w j n b)))
    (fun slot used => read _ (hashOutside s extra slot (regions.transaction slot used).1))

theorem hashOperand (i : Input s extra) (regions : BorrowedRegions i) (r : Layout Width WalkHashOps.width)
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (sel : UInt8)
    (old : holds i refs os f st) (pos : Positioned (ports s extra) origin pc len os f) :
    let row := (hashArea s extra).inside r
    Option.Rel (fun g (v : Bytes × ReleaseMachine.State) => valueOf row g=v.1 ∧ holds i refs os g v.2 ∧
      ∃ paid,Stable s 64 cs (workspace extra) f paid ∧ ∀ j,row.localPin j=none → g j=paid j)
      (eval (WalkValue.source (MountedSeed.store s extra) row (by decide)
        (PresentedWalk.fee s 64 cs (workspace extra)) sel.toNat (.action .skip)) f)
      (ReleaseMachine.source os.head? sel st) := by
  let w := workspace extra
  dsimp only
  rw [WalkValue.source_fee]
  exact operand i _ refs os f st sel old pos regions.meter (down _ _ _ (hashStore s extra))
    (down _ _ _ (hashOutside s extra _ (PresentedWalk.scanned_extension s 64 cs w)))
    (down _ _ _ (hashContext s extra))
    (fun j n b => down _ _ _ (hashOutside s extra _ (PresentedWalk.controlField_extension s 64 cs w j n b)))
    (fun slot used => down _ _ _ (hashOutside s extra _ (regions.transaction slot used).1))

end RegScript.NanoBase.MountedTrace
