import WalkExecBatchStatus

/-! Read the continuation ID with the real batch visitor. Join its
  return or descriptor lookup to the driver trace, retaining the
  updated cursor and the surviving return stack on every path. -/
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

variable {f : Suspended} {fs : List Suspended} {wire : List UInt8} {l : Site}

structure DriverCode (text : List Nat) (site start : Nat) (l : Site) : Prop where
  image : Link.Image text
  entry : ExecEntry (loadLinked text 0) site start
  check : ReturnCode (loadLinked text 0) site
  batch : BatchContinue (loadLinked text 0) site l
  visit : Batch.FromEntry text l
  status : ExecExit (loadLinked text 0) site
  exit : DequeExit (loadLinked text 0) site

/-- A direct visit also has a 112-byte walk frame above the visitor. -/
def VisitWrites (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-4016 ∨ v 2 ≤ k) → (k < v 2+10104 ∨ v 2+10112 ≤ k) → a k = m k

theorem VisitWrites.stack (same : VisitWrites v a m) (stack : ReturnStack v m fs) :
    ReturnStack v a fs := by
  apply stack.keep
  · exact fun k lo hi => same k (by omega) (by omega)
  unfold returnBase
  exact fun k lo hi => same k (by omega) (by omega)

private theorem Driver.visited {back : Cpu} {choice : Decision}
    (d : Driver text domain s v w caller pc m owner (l.start-36))
    (call : BatchCall v w site) (code : DriverCode text site start l)
    (steps : Link.Runs text fuel s back) (same : VisitWrites v a m)
    (out : Batch.FirstOutcome text domain back l w (site+264) (poolBase v) count a choice) :
    VisitOutcome text domain s v caller pc a site owner l count choice := by
  have spills : ∀ k, v 2+22472 ≤ k → k < v 2+22576 → a k = m k :=
    fun k lo hi => same k (by omega) (by omega)
  have resume (t : Registers) (saved : Preserved w t)
      (hit : Link.AtPC text domain back (Batch.guardSteps w+79) (site+264) t a) :
      Driver text domain s v t caller pc a owner (site+264) := by
    obtain ⟨_, run, ready, ram⟩ := hit
    exact d.update (fuel := fuel+(Batch.guardSteps w+79))
      ⟨_, steps.append run, ready, ram⟩ (fun i _ h => saved i h) spills
  cases choice with
  | invalid =>
    obtain ⟨_, saved, result, hit⟩ := out
    exact (resume _ saved hit).rejected code.batch code.image code.status code.exit
      (by rw [result]; decide)
  | complete =>
    obtain ⟨_, saved, result, hit⟩ := out
    exact (resume _ saved hit).continued code.batch code.image result
  | routine id =>
    obtain ⟨small, t, number, active, more, _, run, ready, ram⟩ := out
    exact ⟨small, w, t, _, d.args, d.frame.keepAboveReturns spills, d.regs, call, active,
      number, more.trans call.more, _, steps.append run, ready, ram⟩

def Visited (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) (l : Site) (count : Nat)
    (f : Suspended) (wire : List UInt8) (fs : List Suspended) :=
  let rest := f.reader.unread wire
  ∃ a, VisitWrites v a m ∧ ReturnStack v a fs ∧
    readLE a 8 (v 2+10104) = f.pos + min 1 rest.length ∧
    VisitOutcome text domain s v caller pc a site owner l count (Batch.onWire true count rest)

theorem AtBatch.visit (run : AtBatch text domain s v caller pc m site owner l)
    (code : DriverCode text site start l) (entry : DequeCaller domain v caller pc)
    (stack : ReturnStack v m fs) (saved : Resumed v m origin f)
    (data : BatchSource domain v m origin f wire count) :
    Visited text domain s v caller pc m site owner l count f wire fs := by
  obtain ⟨w, d, call⟩ := run
  obtain ⟨_, back, steps, ready, ram⟩ := d.hit
  have := d.args.sp
  obtain ⟨sep, input⟩ := data.input (more := true) entry saved (by omega) call.reader call.more
  obtain ⟨a, out, pos, keep⟩ := code.visit ready ram (call.first d.args entry data.pool) sep input
  have same : VisitWrites v a m := by
    unfold Batch.base at keep
    rw [call.reader, d.args.sp] at keep
    exact fun k low high => keep k (by omega) high
  rw [call.reader] at pos
  exact ⟨a, same, same.stack stack, pos, d.visited call code steps same out⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
