import WalkExecBatchInput
import WalkExecFree

/-! Return from a continuation visit. The terminator goes back to
  the return-stack check. Invalid records take the normal cleanup
  path with the original storage owner. -/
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

variable {f : Suspended} {wire : List UInt8} {l : Site}

theorem BatchSource.restored (data : BatchSource domain v m origin f wire count)
    (entry : DequeCaller domain v caller pc) :
    BatchSource domain v (returnRAM v m n origin f) origin f wire count := by
  have := data.bytes.outside
  have := entry.top
  have := entry.machine
  have := entry.high
  refine ⟨data.window, data.bytes.keep ?_, (read_same _ _ ?_).trans data.pool,
    data.directory.fits, data.directory.small, (read_same _ _ ?_).trans data.directory.size,
    data.directory.mapped⟩
  · exact fun k lo hi => returnRAM.keep (by omega) (.inr (by omega)) (by omega)
  · exact fun k lo hi => returnRAM.keep (by omega) (.inr (by omega)) (by omega)
  unfold poolBase
  exact fun k lo hi => returnRAM.keep (by omega) (.inr (by omega)) (by omega)

theorem Driver.continued (d : Driver text domain s v w caller pc m owner (site+253))
    (code : BatchContinue (loadLinked text 0) site l) (image : Link.Image text)
    (complete : w 10 = 1) :
    AtLoop text domain s v caller pc m site owner := by
  obtain ⟨fuel, hit⟩ := d.hit
  have step : Link.AtPC text domain s (fuel+1) (site+215) w m := by
    apply hit.then_tail image (by decide)
    rw [code.status, complete, d.regs.complete, if_pos rfl]
  exact ⟨_, d.advance step (.refl _)⟩

theorem Driver.rejected (d : Driver text domain s v w caller pc m owner (site+253))
    (code : BatchContinue (loadLinked text 0) site l) (image : Link.Image text)
    (status : ExecExit (loadLinked text 0) site) (exit : DequeExit (loadLinked text 0) site)
    (failure : w 10 ≠ 1) :
    ThroughFree text domain s v caller pc m site owner false := by
  obtain ⟨fuel, hit⟩ := d.hit
  have step : Link.AtPC text domain s (fuel+1) (site+254) w m := by
    apply hit.then_tail image (by decide)
    rw [code.status, d.regs.complete, if_neg failure]
  have stop := step.then_tail image (by decide) (code.failure w)
  have cleanup : Cleanup text domain s v caller pc m site owner false :=
    ⟨_, _, stop.then_tail image (by decide) (status.failed rv w), d.frame.resultReg _,
      d.regs.owned, d.regs.owned ▸ d.args.fits 9, rfl⟩
  exact cleanup.free status exit image

def VisitOutcome (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) (l : Site) (count : Nat) : Decision → Prop
  | .complete => AtLoop text domain s v caller pc m site owner
  | .invalid => ThroughFree text domain s v caller pc m site owner false
  | .routine id => id.toNat < count ∧ ∃ w t fuel, TableArgs domain v w ∧
      DequeFrame domain v w caller pc m ∧ ExecRegs v w owner ∧ BatchCall v w site ∧
      Batch.Active domain w (site+253) (poolBase v) t m ∧ t 10 = id.toNat ∧ t 20 = 1 ∧
      Link.AtPC text domain s fuel (l.start+14) t m

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
