import RegScript.Nano.Values.ProgramSlice
import RegScript.Nano.Mounted.Depth

set_option maxRecDepth 8192

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk

private abbrev cs := RawSpend.cells

private theorem byte (pins : Fin 8 → Fin m) (k : UInt8) (f : Frame m) (next : Nat → Plan m)
    (read : octet f pins = k) : eval (.word pins 255 next) f = eval (next k.toNat) f := by
  exact TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat read) (by have := k.toNat_lt;omega)

private theorem route (s : PresentedFrame.Shape) (extra : Nat) (ops : Handlers (M s extra))
    (h : UInt8) (defs : Bool) (call : Call (M s extra)) (pc : Nat) (refs : List (Ordinal _))
    (ifs : Nat) (f : Frame (M s extra)) (family : h.toNat/16=11)
    (head : octet f ((ports s extra).bytes pc)=h)
    (kind : octet f ((ports s extra).bytes (pc+1))=11)
    (sel : octet f ((ports s extra).bytes (pc+2))=15) :
    eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc 3 refs ifs) f =
    eval (WalkFields.sizeProgram (PresentedExecution.ports s cs extra) (by decide) (programSize s extra)
      (PresentedDirectory.capacity s) ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩) f := by
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ _ _ _ head kind family (.inl (by decide))]
  have arithmetic : ¬WalkArithmetic.handles (11 : UInt8).toNat := by decide
  have encoding : ¬(44≤(11 : UInt8).toNat ∧ (11 : UInt8).toNat≤46) := by decide
  have decoded : WalkOrdinary.decode (11 : UInt8).toNat=some .size := rfl
  simp only [PresentedWalk.arms,if_neg arithmetic,if_neg encoding,decoded,if_pos (by decide : (11 : UInt8).toNat=11)]
  erw [byte _ _ _ _ sel]
  simp only [UInt8.ofNat_toNat,if_true,PresentedExecution.handlers,WalkHashOps.plan,family]
  erw [byte _ _ _ _ kind]
  simp only [if_neg (by decide : (11 : UInt8).toNat≠14),WalkFields.plan,family]
  erw [byte _ _ _ _ kind]
  rfl

private theorem source (host : ReleaseMachine.Host) (os : List Nat) (offset : Nat) (h : UInt8)
    (st : ReleaseMachine.State) (family : h.toNat/16=11) :
    ReleaseMachine.ordinary host os offset h [11,15] st =
      (ReleaseMachine.write (h.toNat%16) (ReleaseWords.word host.program.length) {st with code:=[]}).map Prod.snd := by
  rw [FramedPolicy.ordinary _ _ _ _ _ _ _ family rfl (by decide)]
  exact finishWrite _ _ {st with code:=[]} rfl

/-- The reserved selector is read before any scalar source lookup. Its
value comes from the authenticated length of the current program. -/
theorem sizeProgramAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra))
    (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (e : ReleaseHost.Envelope)
    (program : host.program=e.program)
    (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (input : DirectoryMachine.Input (MountedScan.registers s i.admission) (e.program.map UInt8.toFin))
    (h : UInt8) (pc len w ifs offset : Nat) (family : h.toNat/16=11)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [11,15])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [11,15] st) := by
  obtain ⟨width,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := wire 0 (by simp)
  have kind : octet f ((ports s extra).bytes (pc+1))=11 := wire 1 (by simp)
  have sel : octet f ((ports s extra).bytes (pc+2))=15 := wire 2 (by simp)
  obtain ⟨read,fits⟩ := programSize_eq i e auth input refs os f st old
  rw [show w=3 by simpa using width,route s extra ops h defs call pc refs ifs f family head kind sel,
    source host os offset h st family,program,WalkFields.sizeProgram,TapeInvocation.selectWord _ _ _ _ _ read fits]
  exact payloadWrite i refs os f {st with code:=[]} (framedCode i refs os f st old [])
    ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩ _ _ rfl (by simp [ReleaseWords.word,VM.bigEndian])
    (fun slot h => ⟨(regions.payload slot h).1,(regions.payload slot h).2.1⟩)

end RegScript.NanoBase.MountedTrace
