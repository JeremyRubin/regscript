import WalkExecRestored
import WalkExecInspect

/-! Compose the depth check, decrement, reload, mask reset and
  batch test from the execution loop, before any further calls. -/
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

variable {f : Suspended} {fs : List Suspended}

theorem AtPop.unwind (run : AtPop text domain s v caller pc m site owner fs.length)
    (code : ReturnCode (loadLinked text 0) site) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) (stack : ReturnStack v m (f::fs))
    (programBase : readLE m 8 (v 10+80) = origin) (fits : origin+f.first < 2^64) :
    let a := returnRAM v m fs.length origin f
    ReturnStack v a fs ∧ Resumed v a origin f ∧
      AfterPop text domain s v caller pc a site owner f.batch := by
  obtain ⟨w, d, regs⟩ := run
  have small := stack.small
  rw [List.length_cons] at small
  have limit : fs.length < 255 := small
  obtain ⟨_, popped, idx, slot⟩ := d.pop code image regs limit
  have := entry.top
  have := entry.machine
  have := entry.high
  have base : readLE (popCount v m fs.length) 8 (v 10+80) = origin :=
    (read_same _ _ (fun k lo hi => popCount.keep (by omega))).trans programBase
  obtain ⟨_, restored, saved⟩ := popped.reload code image entry stack.pop.2 limit idx slot base fits
  have masked := Driver.masks (site := site) (n := fs.length) restored code image
  obtain ⟨remaining, row⟩ := stack.resumed origin
  have rows := stack.rows
  rw [ReturnRows] at rows
  exact ⟨remaining, rows.1.resumed fits, masked.batch code image entry row limit saved⟩

theorem AtLoop.unwind (loop : AtLoop text domain s v caller pc m site owner)
    (code : ExecEntry (loadLinked text 0) site start)
    (check : ReturnCode (loadLinked text 0) site) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) (stack : ReturnStack v m (f::fs))
    (programBase : readLE m 8 (v 10+80) = origin) (fits : origin+f.first < 2^64) :
    if returnReady v m f then
      let a := returnRAM v m fs.length origin f
      ReturnStack v a fs ∧ Resumed v a origin f ∧
        AfterPop text domain s v caller pc a site owner f.batch
    else FirstExec text domain s v caller pc m site start owner := by
  have inspected := loop.inspect code check image entry stack
  split
  · rename_i ready
    rw [if_pos ready] at inspected
    exact inspected.unwind check image entry stack programBase fits
  rename_i active
  rw [if_neg active] at inspected
  exact inspected

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
