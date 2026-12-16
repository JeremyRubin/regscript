import RegScript.NanoAltPopStage

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe TapeRefinement TapeWalk ControlBranch PresentedExecution ReleaseMachine
private abbrev cs := RawSpend.cells

theorem fromAltAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (_old : holds i refs os f st)
    (host : ReleaseMachine.Host) (h : UInt8) (args : Bytes) (pc len w ifs offset : Nat)
    (header : h.toNat/16=11) (tok : reader i pc len refs.length=.atom w (.ordinary h (26::args)))
    (_borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) (_safe : BorrowedSafe i) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (26::args) st) := by
  exact (TapeBytes.noStackAtom _ _ _ _ _ _ _ h 26 args header (by decide) (by decide) tok).elim

end RegScript.NanoBase.MountedTrace
