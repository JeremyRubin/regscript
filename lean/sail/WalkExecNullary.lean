import WalkExecEnter

/-! From a paid header and the original directory scan, run any
  zero-argument call form to cleanup or the next driver decision.
  The two bytes consumed are the header and the routine ID. -/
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
variable {id arity : UInt8} {first len mask : Nat} {peak : RoutineDepth.Frames}
variable {cost : Nat} {defs : List ReleaseControl.Routine}
  {defn : ReleaseControl.Routine} {wire : List UInt8}

def Nullary (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (program : List UInt8)
    (count addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32)
    (cur : Suspended) (fs : List Suspended) (live peak : RoutineDepth.Frames)
    (b id : UInt8) (bs : List UInt8) (first len : Nat) :=
  debit 1 work = some (true, Batch.unitCost work) ∧
    ∃ w a, let initial := Batch.update w (consumed w cur.len b (id::bs) m)
                              (Batch.unitCost work) (calls+1)
      ExecCall v w site owner ∧ VisitWrites v a initial ∧ TableIntact v a m ∧
      if b = 0x5e ∧ fs ≠ [] then ThroughFree text domain s v caller pc a site owner false
      else RecordResult text domain s v caller pc a site owner (Batch.unitCost work) (calls+1) b id
        (fun mem paid number => Entered text domain s v caller pc mem site start owner l program
          count addr bytes paid number ((cur.afterId program).afterId program) fs live peak b
          first len)

theorem CallHeader.nullary
    (header : CallHeader text domain s v caller pc m site start owner l program dir.routines.length
      addr bytes work calls cur fs b (id::bs) live)
    (code : Layout text start l) (driver : DriverCode text site start l)
    (execute : Batch.Execute (loadLinked text 0) l) (invoke : Batch.Invoke text l)
    (entry : DequeCaller domain v caller pc) (head : cur.rest program = b::id::bs)
    (data : RuntimeDirectory domain v z program (caller 11) addr bytes dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (recorded : Recorded v 0 z defs)
    (table : TableIntact v m z)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some 0)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn) :
    Nullary text domain s v caller pc m site start owner l program dir.routines.length addr bytes
      work calls cur fs live defn.peak b id bs first wire.length := by
  obtain ⟨paid, w, call, headerFields, a, writes, result⟩ := header
  have intact := writes.driver.table.trans headerFields
  refine ⟨paid, w, a, call, writes, intact, ?_⟩
  split
  · rename_i nested
    rw [if_pos nested] at result
    exact result
  rename_i allowed
  rw [if_neg allowed] at result
  obtain ⟨state, shared, out⟩ := result
  have same := intact.trans table
  obtain ⟨fields, target⟩ := data.routine parsed recorded same inputs body summary
  have choice : Batch.onWire false dir.routines.length ((cur.afterId program).rest program) =
      .routine id := by
    rw [Suspended.rest_after head]
    simp [Batch.onWire, decideId, target.number]
  rw [choice] at out
  apply (DirectOutcome.record out code driver execute entry state shared fields).map
  intro mem remaining number untouched args
  exact args.nullary code driver invoke entry
    (data.routine parsed recorded (untouched.trans same) inputs body summary).2

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
