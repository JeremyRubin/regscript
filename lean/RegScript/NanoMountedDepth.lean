import RegScript.NanoStackDepth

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
    old.1.room,old.1.atStream,old.1.stream,old.1.context,old.1.overflow⟩,old.2⟩

theorem stackRoute (s : PresentedFrame.Shape) (bs cs w : Nat) (short : 8≤bs) (ops : Handlers (PresentedWalk.size s bs cs w))
    (h k : UInt8) (pc len : Nat) (lo : 22≤k.toNat) (hi : k.toNat≤26) :
    (PresentedWalk.arms s bs cs w short ops).policy h k pc len=
      WalkStack.plan (PresentedWalk.store s bs cs w) (rowTemp s bs cs w) short (PresentedWalk.pins s bs cs w).bytes
        (fun fuel => PresentedWalk.cost s bs cs w fuel 0) (h.toNat%16) k.toNat pc len := by
  have in_ : k.toNat=22 ∨ k.toNat=23 ∨ k.toNat=24 ∨ k.toNat=25 ∨ k.toNat=26 := by omega
  have route : ¬WalkArithmetic.handles k.toNat ∧ ¬(0x2c≤k.toNat ∧ k.toNat≤0x2e) ∧ WalkOrdinary.decode k.toNat=none := by
    rcases in_ with h|h|h|h|h <;>rw [h] <;>decide
  simp only [PresentedWalk.arms,if_neg route.1,if_neg route.2.1,route.2.2,if_pos (And.intro lo hi)]
  rfl

theorem depthAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (_old : holds i refs os f st)
    (host : ReleaseMachine.Host) (h : UInt8) (args : Bytes) (pc len w ifs offset : Nat)
    (header : h.toNat/16=11) (tok : reader i pc len refs.length=.atom w (.ordinary h (22::args)))
    (_borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (22::args) st) := by
  exact (TapeBytes.noStackAtom _ _ _ _ _ _ _ h 22 args header (by decide) (by decide) tok).elim

end RegScript.NanoBase.MountedTrace
