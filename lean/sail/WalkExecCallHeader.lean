import WalkExecDirectRun

/-! Compose the header debit, packed dispatch and visitor's ID read
  from one walk_step entry. The ID decision sees the tail after the
  header, with no implicit lookahead beyond the active slice. -/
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

theorem Suspended.rest_after (head : cur.rest program = b::bs) :
    (cur.afterId program).rest program = bs := by
  have same : (cur.afterId program).reader = cur.reader.skip 1 := by
    unfold Suspended.afterId
    rw [head]
    have : min 1 (b::bs).length = 1 := by simp
    rw [this]
    rfl
  change (cur.afterId program).reader.unread (program.drop cur.first) = bs
  rw [same, CSource.Reader.unread_skip]
  change (cur.rest program).drop 1 = bs
  rw [head]
  rfl

theorem IsCall.pending (kind : IsCall b) : Pending (poolBase v) b := by
  refine ⟨by intro h; unfold poolBase at h; omega, fun _ => ?_⟩
  rcases kind with rfl|rfl|rfl <;> decide

def CallHeader (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (program : List UInt8)
    (count addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32)
    (cur : Suspended) (fs : List Suspended) (b : UInt8) (bs : List UInt8)
    (live : RoutineDepth.Frames) :=
  debit 1 work = some (true, Batch.unitCost work) ∧
    ∃ w, let a := Batch.update w (consumed w cur.len b bs m) (Batch.unitCost work) (calls+1)
      ExecCall v w site owner ∧ TableIntact v a m ∧
      ReadCall text domain s v caller pc a site start owner l program count addr bytes
        (Batch.unitCost work) (calls+1) (cur.afterId program) fs b live

theorem AtWalk.readCall
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (headers : Headers text bytes addr start) (code : Layout text start l)
    (driver : DriverCode text site start l) (guard : Batch.Guard (loadLinked text 0) l)
    (invoke : Batch.Invoke text l) (entry : DequeCaller domain v caller pc)
    (head : cur.rest program = b::bs) (kind : IsCall b) (shared : SharedDepth v m cur live)
    (funded : work.remaining.toNat ≠ 0) :
    CallHeader text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs b bs live := by
  obtain ⟨paid, w, step, intact, keep⟩ :=
    walk.instruction headers entry head kind.pending funded
  exact ⟨paid, w, step.call, intact,
    step.readCall code driver guard invoke entry (keep live shared) kind⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
