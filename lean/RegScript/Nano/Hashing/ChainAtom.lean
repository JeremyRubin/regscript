import RegScript.Nano.Hashing.ChainChoice
import RegScript.Nano.Hashing.ChainSource
import RegScript.Nano.Hashing.ChainData

set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame ControlBranch TapeRefinement TapeWalk WalkHashOps
private abbrev cs := RawSpend.cells

theorem chainAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (sha : host.context.sha256=Hash.sha256)
    (h a b stop packed count : UInt8) (tags : Bytes) (pc len width ifs offset : Nat)
    (family : h.toNat/16=14) (size : count.toNat=tags.length) (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom width (.ordinary h (a::b::stop::packed::count::tags))) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (PresentedExecution.workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc width refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (a::b::stop::packed::count::tags) st) := by
  let area := hashArea s extra
  let p := PresentedExecution.ports s cs extra
  let dst := h.toNat%16
  obtain ⟨extent,bytes⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by
    have read := bytes 0 (by simp);rw [Nat.add_zero] at read;exact read
  have end_ : pc+width=pc+5+1+tags.length := by simp only [List.length_cons] at extent;omega
  have wire : GatherBytes i refs os (pc+5) (count::tags) := gatherBytes i refs os h [a,b,stop,packed] count tags pc len width tok
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head (by omega),chainSource host os offset h a b stop packed count tags st family old.1.fits]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,family]
  change Option.Rel _ (eval (WalkHashOps.chain p area (by decide) (hashCharge s extra) dst pc width) f) _
  let gate := fun (first stop packed : Nat) =>
    chainData s extra dst (1+packed/32) (1+packed%32) first (stop-first) (pc+5) (pc+width)
  let model := fun (state : Bytes) (first : Nat) (t : ReleaseMachine.State) =>
    let aw := 1+packed.toNat/32
    let n := 1+packed.toNat%32
    (WalkSegments.limited os.head? (1024-aw-n) t).bind fun q => chainEnd host.context dst aw n first (stop.toNat-first) state q.1 q.2
  apply chainChoice i regions refs os f st old h a b stop packed count tags pc len width pos tok gate model (holds i refs os)
  intro z state first t live code placed node fit n
  dsimp only [gate,model]
  rw [end_]
  exact chainData_eq i regions refs os origin pc len z t live placed host.context sha dst _ _ first _ (pc+5) state
    (by omega) (by have := packed.toNat_lt;omega) (by have := stop.toNat_lt;omega) n node count tags code wire size

end RegScript.NanoBase.MountedTrace
