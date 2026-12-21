import RegScript.Nano.Stack.PickStage
import RegScript.Nano.Stack.StackIndex

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe ControlBranch TapeRefinement TapeWalk PresentedExecution ReleaseMachine

private abbrev cs := RawSpend.cells
private theorem limit : 255≤cs-1 := by decide
set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

private theorem opcode (state : Layout (StoreFrame.size bs cells) m) (tmp : Layout Width m) (short : 8≤bs)
    (bytes : UlebSelect.BytePins m) (fee : Nat → Body m) (h : UInt8) (pc : Nat) (take : Bool) :
    WalkStack.plan state tmp short bytes fee (h.toNat%16) (if take then 24 else 23) pc 3=
      .word (bytes (pc+2)) 255 (fun sel => WalkValue.source state tmp short fee sel
        (WalkStack.index tmp sel (cells-1) (WalkStack.stackAt state tmp short fee take (h.toNat%16)))) := by cases take <;>rfl

/-- The standalone PICK and ROLL plans read the tag at pc+2. No
declared instruction token is assumed for these marker bytes. -/
theorem pickPlan (i : Input s extra) (h : UInt8) (take : Bool)
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (pos : Positioned (ports s extra) origin pc len os f)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) (safe : BorrowedSafe i) :
    let state := MountedSeed.store s extra
    let bytes := (ports s extra).bytes
    let tmp := rowTemp s 64 cs (workspace extra)
    let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
    let tag := octet f (bytes (pc+2))
    Option.Rel (holds i refs os)
      (eval (WalkStack.plan state tmp (by decide) bytes fee (h.toNat%16) (if take then 24 else 23) pc 3) f)
      ((ReleaseMachine.source os.head? tag st).bind (fun p => WalkStack.stackResult p.2 tag p.1 (h.toNat%16) take)) := by
  intro state bytes tmp fee tag
  let follow := WalkStack.stackAt state tmp (by decide) fee take (h.toNat%16)
  rw [opcode,TapeInvocation.selectWord _ _ _ _ _ (show number f (bytes (pc+2))=tag.toNat from rfl) (by have := tag.toNat_lt;omega),
    WalkValue.source_bind]
  apply thenStep (readTemp i refs os f st tag old pos safe borrow)
  intro g pair _ seen held
  obtain ⟨x,v⟩ := pair
  rw [WalkStack.index_eq tmp tag (cs-1) follow g st v os.head? x seen held.1 limit,WalkStack.stackResult]
  cases num : ReleaseWords.numeric tag x with
  | none => exact .none
  | some age =>
    simp only [Option.bind_some]
    by_cases fit : age.toNat≤cs-1
    · rw [if_pos fit];exact stackAtAge i refs os g v held.2 _ age.toNat take borrow safe
    · have beyond : cs≤age.toNat := by omega
      rw [if_neg fit,stackTooFar v age.toNat (h.toNat%16) take held.2.1.fits beyond];exact .none

end RegScript.NanoBase.MountedTrace
