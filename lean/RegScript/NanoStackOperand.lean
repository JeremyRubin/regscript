import RegScript.NanoMountedDepth
import RegScript.NanoMountedOperand

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame TapeRefinement TapeWalk ControlBranch PresentedExecution ReleaseMachine

private abbrev cs := RawSpend.cells
set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

/-- Decode the single source selector used by PICK, ROLL and TOALT. -/
theorem stackSelector (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (start : holds i refs os f st)
    (h k : UInt8) (args : Bytes) (pc len w ifs : Nat) (op : 23≤k.toNat ∧ k.toNat≤25)
    (hdr : h.toNat/16=11) (tok : reader i pc len refs.length=.atom w (.ordinary h (k::args))) :
    let bytes := (ports s extra).bytes
    let tag := octet f (bytes (pc+2))
    let state := MountedSeed.store s extra
    let tmp := rowTemp s 64 cs (workspace extra)
    let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
    args=[tag] ∧ eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f=
      eval (WalkStack.plan state tmp (by decide) bytes fee (h.toNat%16) k.toNat pc 3) f := by
  intro bytes tag state tmp fee
  have width := TapeBytes.stackSize _ _ _ _ _ _ _ h k args hdr (by omega) (by omega) tok
  have different : k≠22 ∧ k≠26 := by
    constructor
    · intro same;have bad : 23≤(22:UInt8).toNat := same ▸ op.1;exact (by decide : ¬23≤(22:UInt8).toNat) bad
    · intro same;have bad : (26:UInt8).toNat≤25 := same ▸ op.2;exact (by decide : ¬(26:UInt8).toNat≤25) bad
  rw [TapeBytes.stackWidth,if_neg (by simp [different.1,different.2])] at width
  obtain ⟨size,wire⟩ := ordinaryPins i refs os f st start tok
  have a : args.length=1 := by simp only [List.length_cons] at size;omega
  have first : octet f (bytes pc)=h := by
    have got := wire 0 (by simp)
    change octet f (bytes (pc+0))=h at got
    simpa only [Nat.add_zero] using got
  have kind : octet f (bytes (pc+1))=k := wire 1 (by simp)
  constructor
  · match args with
    | [u] => exact congrArg (fun z => [z]) (wire 2 (by simp)).symm
    | [] | _::_::_ => simp at a
  · rw [TapeBytes.policy _ _ _ _ _ _ _ _ f h k first kind hdr (.inl (by omega)),stackRoute _ _ _ _ _ ops h k pc w (by omega) (by omega),width]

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
