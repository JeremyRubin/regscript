import WalkExecDirectId

/-! Run the execution visitor guard and first ID from a paid handler.
  The on-wire decision uses the remaining bytes of this active range,
  even when more program bytes follow the range. -/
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

variable {cur f : Suspended} {fs gs : List Suspended} {l : Site}
  {b : UInt8} {bs : List UInt8} {calls : UInt32} {live : RoutineDepth.Frames}

def ReadCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (program : List UInt8)
    (count addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32)
    (cur : Suspended) (fs : List Suspended) (b : UInt8) (live : RoutineDepth.Frames) :=
  ∃ a, VisitWrites v a m ∧
    if b = 0x5e ∧ fs ≠ [] then ThroughFree text domain s v caller pc a site owner false
    else ExecutionState domain v a (caller 11) program count addr bytes work calls
        (cur.afterId program) fs ∧
      SharedDepth v a (cur.afterId program) live ∧
      DirectOutcome text domain s v caller pc a site start owner l count b
        (Batch.onWire false count (cur.rest program))

theorem Instruction.readCall
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : Layout text start l) (driver : DriverCode text site start l)
    (guard : Batch.Guard (loadLinked text 0) l) (invoke : Batch.Invoke text l)
    (entry : DequeCaller domain v caller pc)
    (shared : SharedDepth v m cur live) (kind : IsCall b) :
    ReadCall text domain s v caller pc m site start owner l program count addr bytes work calls
      cur fs b live := by
  obtain ⟨t, fuel, saved, call, hit⟩ := step.direct code kind
  by_cases bad : b = 0x5e ∧ fs ≠ []
  · obtain ⟨rfl, nested⟩ := bad
    obtain ⟨spills, writes, out⟩ := call.reject hit guard invoke entry step.state.driver shared nested
    refine ⟨_, writes, ?_⟩
    rw [if_pos ⟨rfl, nested⟩]
    exact (saved.keep spills).failed code driver out
  have allowed : b = 0x5e → fs = [] := fun h => Classical.byContradiction (fun n => bad ⟨h,n⟩)
  obtain ⟨a, back, spills, writes, next, runs, out⟩ :=
    call.visit hit driver.visit entry step.state.driver shared kind allowed
  refine ⟨a, writes, ?_⟩
  rw [if_neg bad]
  exact ⟨step.state.driven entry writes.driver next,
    writes.driver.control shared step.state.driver.depth next.depth,
    (saved.keep spills).readId code driver call runs out (initialId _ _)⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
