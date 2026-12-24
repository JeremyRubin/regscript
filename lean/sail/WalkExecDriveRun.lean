import WalkExecDrive

/-! Compare the finite driver calculation to the linked execution
  loop by induction on the suspended readers. A batch terminator
  can itself expose another finished reader. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {cur f : Suspended} {fs : List Suspended} {l : Site}

theorem AtLoop.run (loop : AtLoop text domain s v caller pc m site owner)
    (code : DriverCode text site start l) (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs) :
    Driven text domain s v caller pc m site start owner l origin program count
      (drive program count fs cur) := by
  induction fs generalizing m cur with
  | nil =>
    rw [drive]
    exact state.walk (loop.noCalls code.entry code.image entry state.stack.count)
  | cons f fs ih =>
    rw [drive]
    split
    · rename_i ready
      obtain ⟨resumed, step⟩ := loop.pop code entry state ready
      apply Driven.before (a := returnRAM v m fs.length origin f) _ .pop
      split
      · rename_i batch
        rw [batch] at step
        have call := step.continueBatch code.batch code.image
        obtain ⟨a, writes, stack, pos, result⟩ := call.visit code entry resumed.stack
          resumed.current (resumed.data.source resumed.bounds)
        have next := resumed.afterId entry writes stack pos
        apply Driven.before _ writes.driver
        change VisitOutcome _ _ _ _ _ _ _ _ _ _ _ (Batch.onWire true count (f.rest program)) at result
        cases decision : Batch.onWire true count (f.rest program) with
        | invalid =>
          rw [decision] at result
          exact ⟨_, fun _ _ _ _ _ => rfl, next, result⟩
        | routine id =>
          rw [decision] at result
          exact ⟨_, fun _ _ _ _ _ => rfl, next, result⟩
        | complete =>
          rw [decision] at result
          exact ih result next
      rename_i plain
      rw [Bool.not_eq_true _ |>.mp plain] at step
      exact ih step resumed
    rename_i active
    have checked := loop.inspect code.entry code.check code.image entry state.stack
    rw [if_neg (mt state.ready.mp active)] at checked
    exact state.walk checked

theorem AtStatus.run (out : AtStatus text domain s v caller pc m site owner 3)
    (code : DriverCode text site start l) (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs) :
    Driven text domain s v caller pc m site start owner l origin program count
      (drive program count fs cur) :=
  (out.more code.status code.image).run code entry state

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
