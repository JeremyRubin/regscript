import RegScript.NanoMountedDepth
import RegScript.NanoMountedOperand

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame TapeRefinement TapeWalk ControlBranch PresentedExecution ReleaseMachine

private abbrev cs := RawSpend.cells
set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

/-- Decode the single source selector used by PICK, ROLL and TOALT. -/
theorem stackSelector (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (_start : holds i refs os f st)
    (h k : UInt8) (args : Bytes) (pc len w ifs : Nat) (op : 23≤k.toNat ∧ k.toNat≤25)
    (hdr : h.toNat/16=11) (tok : reader i pc len refs.length=.atom w (.ordinary h (k::args))) :
    let bytes := (ports s extra).bytes
    let tag := octet f (bytes (pc+2))
    let state := MountedSeed.store s extra
    let tmp := rowTemp s 64 cs (workspace extra)
    let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
    args=[tag] ∧ eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f=
      eval (WalkStack.plan state tmp (by decide) bytes fee (h.toNat%16) k.toNat pc 3) f := by
  exact (TapeBytes.noStackAtom _ _ _ _ _ _ _ h k args hdr (by omega) (by omega) tok).elim

private theorem weaken {a : Option α} {b : Option β} (h : Option.Rel r a b) (imp : ∀ x y,r x y → q x y) : Option.Rel q a b := by
  cases h with
  | none => exact .none
  | some known => exact .some (imp _ _ known)

theorem readTemp (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (sel : UInt8)
    (old : holds i refs os f st) (pos : Positioned (ports s extra) origin pc len os f) (safe : BorrowedSafe i)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) :
    let state := MountedSeed.store s extra
    let tmp := rowTemp s 64 cs (workspace extra)
    let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
    Option.Rel (fun g (v : Bytes × ReleaseMachine.State) => valueOf tmp g=v.1 ∧ holds i refs os g v.2)
      (eval (WalkValue.source state tmp (by decide) fee sel.toNat (.action .skip)) f) (ReleaseMachine.source os.head? sel st) := by
  intro state tmp fee
  let w := workspace extra
  have related := operand i tmp refs os f st sel old pos safe (before_symm _ _ (rowTemp_store s 64 cs w))
    (beforeRow _ _ _ _ _ (PresentedWalk.scanned_arithmetic s 64 cs w))
    (fun j => beforeRow _ _ _ _ _ (PresentedWalk.extension_arithmetic s 64 cs w) ((Product.right _ extra).pin j))
    (fun j n bound => beforeRow _ _ _ _ _ (PresentedWalk.controlField_arithmetic s 64 cs w j n bound))
    (fun slot used => beforeRow _ _ _ _ _ (borrow slot used))
  exact weaken related (fun _ _ known => ⟨known.1,known.2.1⟩)

end RegScript.NanoBase.MountedTrace
