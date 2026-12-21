import RegScript.Nano.Values.JoinSegments
import RegScript.Nano.Segments.GatherCount

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk WalkHashOps WalkSegments
private abbrev cs := RawSpend.cells

theorem joinAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra))
    (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (h count : UInt8) (tags : Bytes) (pc len w ifs offset : Nat)
    (family : h.toNat/16=6) (size : count.toNat=tags.length)
    (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h (count::tags))) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (count::tags) st) := by
  let area := hashArea s extra
  let p := PresentedExecution.ports s cs extra
  let state := {st with code:=count::tags}
  obtain ⟨width,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by
    have read := wire 0 (by simp)
    rw [Nat.add_zero] at read;exact read
  have endPc : pc+w=pc+1+1+tags.length := by simp only [List.length_cons] at width;omega
  have values := gatherBytes i refs os h [] count tags pc len w tok
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head (by omega),WalkHashOps.joinSource host os offset h (count::tags) st family]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,family]
  change Option.Rel _ (eval (WalkHashOps.join p area (by decide) (h.toNat%16) pc w) f) _
  rw [WalkHashOps.join,WalkHashOps.gather,endPc]
  apply gatherCount i regions refs os origin pc len 520 (by decide) _ (joinFinish (h.toNat%16)) _ count tags (pc+1) f state
    values rfl size (framedCode i refs os f st old _) pos
  intro g qs t code held _ pre _ fit _
  let fuel := VM.units qs.flatten.length
  have costs : fuel<2^32 := by dsimp [fuel,VM.units];omega
  have empty_ : {t with code:=[]}=t := by cases t;simp_all
  rw [show joinFinish (h.toNat%16) qs t=(WalkMeter.chargeState t fuel 0).bind (fun paid => (ReleaseMachine.write (h.toNat%16) qs.flatten paid).map Prod.snd) from
    (empty_ ▸ WalkFields.paidWrite (h.toNat%16) fuel qs.flatten t)]
  simp only [eval]
  apply fieldBind _ _ (fieldCharge i regions.meter refs os g t held fuel costs)
  rintro z u _ ⟨afterFee,stable⟩
  have same := hashRetained s extra stable
  have retained : ((data area).inside buffer).get z=((data area).inside buffer).get g :=
    congrArg (fun v => buffer.get ((Product.left Data WalkSha.width).get v)) same
  exact joinPublish i regions refs os z u afterFee _ qs.flatten (keepPrefix pre retained) fit

end RegScript.NanoBase.MountedTrace
