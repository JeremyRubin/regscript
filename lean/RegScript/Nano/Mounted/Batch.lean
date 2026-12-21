import RegScript.Nano.Mounted.Call
import RegScript.Nano.Walk.BatchFrame

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open ReleaseControl ProgramTokens ControlBranch TapeWalk CandidateProbe MountedScan PresentedExecution

private abbrev cs := RawSpend.cells
private abbrev batchPorts (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.batchPorts s 64 cs (workspace extra)

theorem batchEntry (i : Input s extra) (arms : Handlers (M s extra)) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st)
    (live : Bytes) (plan : DirectorySpans.Plan) (cost : Nat) (d : i.directory=plan.materialize (live.map UInt8.toFin))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s i.admission) (plan,cost))
    (pc len w ifs : Nat) (b : ReleaseBatch.Batch) (tok : reader i pc len refs.length=.atom w (.batch b)) :
    let p := ports s extra
    let q := batchPorts s extra
    let ops := mountedArms s extra arms
    let routines := i.directory.routines.length
    ∃ wire rest v,(List.take len ((registers s i.admission).bytes.toList.drop pc))=176::62::wire ∧
      ReleaseBatch.read routines i.directory.banks.length (520000-i.directory.bankBytes) wire=some (b,rest) ∧
      BatchFrame.plan routines wire=some v ∧
      (BatchFrame.unpack routines wire v).1.decode i.directory.banks.length (520000-i.directory.bankBytes)=some b ∧
      eval (atom p ops false (TapeWalk.invoke p ops) pc w refs ifs) f=
        eval (WalkBatch.replay q (PresentedWalk.cost s 64 cs (workspace extra)) (WalkBatch.scopedCall q (fun id ord => TapeWalk.invoke p ops (.index ord::refs) ifs id))
          (pc+2) routines v) f := by
  dsimp only
  obtain ⟨wire,rest,part,read,wid,_⟩ := TapeBytes.batchPrefix _ _ _ _ _ _ _ tok
  obtain ⟨_,_,record⟩ := h.1.record
  let p := ports s extra
  let q := batchPorts s extra
  let ops := mountedArms s extra arms
  let call := fun id (ord : Layout 8 (M s extra)) => TapeWalk.invoke p ops (.index ord::refs) ifs id
  have bytes := prefixAt s extra f i.admission record.2 pc len (176::62::wire) [] (by simpa using part)
  have count : i.directory.routines.length=plan.routines.length := by simp [d,DirectorySpans.Plan.materialize]
  have small : i.directory.routines.length≤255 := count ▸ Nat.le_trans (ScanBounds.directory _ _ _ parsed).routines (Nat.min_le_right _ _)
  have physical := MountedMain.onFrame s 64 cs (workspace extra) f DirectoryMachine.routines
  rw [record.2] at physical
  obtain ⟨v,planned,decoded,selected⟩ := WalkBatch.framed q (PresentedWalk.cost s 64 cs (workspace extra)) (WalkBatch.scopedCall q call) pc w
    i.directory.routines.length i.directory.banks.length (520000-i.directory.bankBytes) wire rest b f read wid small
    (physical.trans (report.routines.symm.trans count.symm)) (by
      intro j hj
      change octet f (p.bytes (pc+2+j))=_
      rw [show pc+2+j=pc+(j+2) by omega]
      exact bytes (j+2) (by simp;omega))
  refine ⟨wire,rest,v,part,read,planned,decoded,?_⟩
  rw [TapeBytes.batch (ports s extra) _ false _ pc w refs ifs f ⟨bytes 0 (by simp),bytes 1 (by simp)⟩,if_neg Bool.false_ne_true]
  exact selected

end RegScript.NanoBase.MountedTrace
