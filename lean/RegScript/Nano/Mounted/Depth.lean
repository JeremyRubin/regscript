import RegScript.Nano.Stack.StackDepth

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe TapeRefinement TapeWalk ControlBranch PresentedExecution ReleaseMachine

private abbrev cs := RawSpend.cells

/-- Code frames are represented by the raw tape and current program
cursor. Loading the release model's current operand bytes is invisible
to the persistent machine state. -/
theorem framedCode (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (args : Bytes) : holds i refs os f {st with code:=args} :=
  ⟨⟨old.1.record,ArithmeticCall.preservedStore old.1.values _ rfl rfl,old.1.fits,old.1.counters,
    old.1.room,old.1.atStream,old.1.stream,old.1.context,old.1.overflow,old.1.ages,old.1.count⟩,old.2⟩

end RegScript.NanoBase.MountedTrace
