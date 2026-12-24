import RegScript.Nano.Mounted.BankPop
import RegScript.Nano.Mounted.BankReplace

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeRefinement TapeWalk ControlBranch ReleaseMachine

/-- Every scanned named bank instruction, with either ID encoding and
all admissible ages, executes exactly the corresponding release effect. -/
theorem namedBankAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (start : holds i refs os f st)
    (pc len w ifs dst kind id : Nat) (age : Option ReleaseControl.BankAge)
    (positioned : Positioned (ports s extra) origin pc len os f) (tok : reader i pc len refs.length=.atom w (.bank dst kind id age))
    (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra)) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 RawSpend.cells (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      ((ReleaseMachine.bankOp os.head? dst kind id age st).map Prod.snd) := by
  obtain ⟨_,_,_,_,_,_,_,_,lo,hi,_,_⟩ := TapeBytes.bankPrefix _ _ _ _ _ _ _ _ _ _ tok
  have bound : WalkBank.family kind≤6 := by unfold WalkBank.family;split <;>omega
  by_cases flag : WalkBank.front kind id = true
  · exact frontAtom i ops defs call refs os f st start pc len w ifs dst kind id age tok flag borrow safe
  have clear : WalkBank.front kind id = false := by simpa using flag
  rcases (show WalkBank.family kind=0 ∨ WalkBank.family kind=1 ∨ WalkBank.family kind=2 ∨
      WalkBank.family kind=3 ∨ WalkBank.family kind=4 ∨ WalkBank.family kind=5 ∨ WalkBank.family kind=6 by omega) with rd|wr|push|young|old|count|set
  · exact bankReadAtom i ops defs call refs os f st start pc len w ifs dst kind id age positioned tok rd clear borrow safe
  · exact pushAtom i ops defs call refs os f st start pc len w ifs dst kind id age true tok wr clear borrow safe
  · exact pushAtom i ops defs call refs os f st start pc len w ifs dst kind id age false tok push clear borrow safe
  · exact popAtom i ops defs call refs os f st start pc len w ifs dst kind id age false tok young clear borrow safe
  · exact popAtom i ops defs call refs os f st start pc len w ifs dst kind id age true tok old clear borrow safe
  · exact countAtom i ops defs call refs os f st start pc len w ifs dst kind id age tok count clear borrow
  · exact bankReplaceAtom i ops defs call refs os f st start pc len w ifs dst kind id age positioned tok set clear borrow safe

end RegScript.NanoBase.MountedTrace
