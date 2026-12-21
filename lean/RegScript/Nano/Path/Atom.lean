import RegScript.Nano.Path.Node

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame ControlBranch TapeRefinement TapeWalk WalkHashOps
private abbrev cs := RawSpend.cells

theorem pathAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra)) (defs : Bool)
    (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (held : holds i refs os f st)
    (host : ReleaseMachine.Host) (sha : host.context.sha256=Hash.sha256)
    (e : ReleaseHost.Envelope) (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (wire : e.stream=i.stream) (limit : i.stream.length<2^64)
    (h a b mode packed sel : UInt8) (pc len width ifs offset : Nat) (family : h.toNat/16=7)
    (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom width (.ordinary h [a,b,mode,packed,sel])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (PresentedExecution.workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc width refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [a,b,mode,packed,sel] st) := by
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using (ordinaryPins i refs os f st held tok).2 0 (by simp)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head (by omega),pathSource host os offset h a b mode packed sel st family held.1.fits]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,family]
  apply pathChoice i regions refs os f st held host h a b mode packed sel pc len width pos tok
  intro g pre idx t live empty placed preFit small fits pref index
  exact pathNode_eq i regions refs os g t live host sha e auth wire limit _ mode packed sel pre idx empty placed preFit small fits pref index

end RegScript.NanoBase.MountedTrace
