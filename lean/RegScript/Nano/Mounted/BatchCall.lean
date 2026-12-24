import RegScript.Nano.Mounted.BatchData
import RegScript.Nano.Mounted.BankRead

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace RegScript.NanoBase.MountedTrace
open ReleaseControl PresentedExecution TapeWalk TapeRefinement ControlBranch WalkBatch CandidateProbe MountedScan OperandFrame
private abbrev cs := RawSpend.cells
private theorem grid : cs≤2^32 := by decide

/-- CALL and BATCH share the argument readers, cursor file and target
selector. Every successful step reestablishes the same mounted trace. -/
theorem batchRuntime (i : Input s extra) (main : i.borrowed=none)
    (host : ReleaseMachine.Host) (refs os) (ifs : Nat)
    (valid : BatchPolicy.Valid i.directory)
    (rows : ∀ f st,holds i refs os f st → CallRows i f)
    (call : WalkBatch.Invoke (M s extra)) (invoke : ReleaseControl.Invoke ReleaseMachine.State)
    (entered : ∀ f st id,holds i refs os f st → id<i.directory.routines.length →
      Option.Rel (holds i refs os) (eval (call id) f) (invoke os ifs id st)) :
    Runtime (batchPorts s extra) (PresentedWalk.cost s 64 cs (workspace extra)) call
      (callEffects (MountedRelease.effects host i.directory) invoke os ifs) (holds i refs os)
      i.directory (batchCode i) := by
  constructor
  · exact valid
  · exact PresentedWalk.scanned_store s 64 cs (workspace extra)
  · exact fun f st h => (rows f st h).encoded
  · exact fun f st h => (rows f st h).arity
  · exact fun f st h => (rows f st h).counts
  · exact fun f st fuel dispatch h limit count =>
      bill i main host invoke refs os ifs f st fuel dispatch h limit count
  · intro f st dst row h fit
    have good := rowUpdate i main refs os f st h dst row fit
    let v := BankProgram.decodeRow 520 row
    let t := {st with registers := fun k => if k.val=dst.val then v else st.registers k}
    have size := dst.isLt
    have wrote : ReleaseMachine.write dst.val v st=some ((),t) := by
      simp [ReleaseMachine.write,show dst.val≠15 by omega,size,fit,v,guard,t];rfl
    change Option.Rel _ _ ((ReleaseMachine.write dst.val v st).map Prod.snd)
    rw [wrote,Option.map_some]
    exact .some good
  · intro f st id age h
    rw [cellAt_peek (batchPorts s extra) f st id age grid h.1.values h.1.fits]
    simp only [Int.natCast_nonneg,if_true,Int.toNat_natCast]
    exact (batchPeek st id age).symm
  · intro f st sel v h bound k
    rw [←h.1.count] at bound
    exact WalkBank.cursor_eq _ sel v k f st h.1.ages bound
  · intro f st sel v age t h _ moved
    have selected : ReleaseMachine.moveCursor sel v st=some (age,t) := moved
    have free : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra) := by
      intro slot used;rw [main] at used;contradiction
    exact ⟨(WalkBank.move_result selected).1,
      (ageChange i refs os f st t (some (.cursor sel v)) age h free selected).1⟩
  · exact entered

end RegScript.NanoBase.MountedTrace
