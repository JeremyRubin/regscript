import WalkExecCallHeader
import WalkExecPreserve

/-! The three call forms reach the same argument reader with
  different bookkeeping. Only BATCH charges a record debit, and
  only RESTORE installs the mask for the active call. -/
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

def AtArguments (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (program : List UInt8)
    (count addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32)
    (cur : Suspended) (fs : List Suspended) (live : RoutineDepth.Frames) (b id arity : UInt8) :=
  ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs ∧
    SharedDepth v m cur live ∧
    ∃ w t fuel, WalkCaller domain v w t caller pc m site owner ∧
      DirectCall v (callee start t) start b ∧
      Batch.Arguments text domain s l (callee start t) (start+277) (poolBase v) fuel m
        (row v id.toNat) arity

def RecordResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) (work : Work) (calls : UInt32) (b id : UInt8)
    (post : RAM → Work → UInt32 → Prop) :=
  let next := fun a work calls => TableIntact v a m ∧ post a work calls
  if b = 0x5d then
    if work.remaining.toNat = 0 then
      debit 1 work = some (false, work) ∧ ThroughFree text domain s v caller pc m site owner false
    else
      debit 1 work = some (true, Batch.unitCost work) ∧
        next (Batch.update v m (Batch.unitCost work) (calls+1)) (Batch.unitCost work) (calls+1)
  else if b = 0x5e then
    let mask := readLE m 2 (row v id.toNat+24)
    let a := Batch.preserve (poolBase v) m mask
    readLE a 2 (v 2+10056) = 32767 ^^^ mask ∧ next a work calls
  else next m work calls

theorem RecordResult.map {post next : RAM → Work → UInt32 → Prop}
    (out : RecordResult text domain s v caller pc m site owner work calls b id post)
    (step : ∀ a paid number, TableIntact v a m → post a paid number → next a paid number) :
    RecordResult text domain s v caller pc m site owner work calls b id next := by
  have keep (a : RAM) (paid : Work) (number : UInt32)
      (h : TableIntact v a m ∧ post a paid number) : TableIntact v a m ∧ next a paid number :=
    ⟨h.1, step _ _ _ h.1 h.2⟩
  unfold RecordResult at *
  dsimp only at out ⊢
  split
  · rename_i batch
    rw [if_pos batch] at out
    split
    · rename_i empty
      rw [if_pos empty] at out
      exact out
    rename_i funded
    rw [if_neg funded] at out
    exact ⟨out.1, keep _ _ _ out.2⟩
  rename_i single
  rw [if_neg single] at out
  split
  · rename_i restore
    rw [if_pos restore] at out
    exact ⟨out.1, keep _ _ _ out.2⟩
  rename_i direct
  rw [if_neg direct] at out
  exact keep _ _ _ out

private theorem recordUpdate (same : w 10 = v 10) :
    Batch.update w m work calls = Batch.update v m work calls := by
  unfold Batch.update
  rw [same]

theorem DirectOutcome.record
    (out : DirectOutcome text domain s v caller pc m site start owner l count b (.routine id))
    (code : Layout text start l) (driver : DriverCode text site start l)
    (execute : Batch.Execute (loadLinked text 0) l) (entry : DequeCaller domain v caller pc)
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs)
    (shared : SharedDepth v m cur live) (fields : Selection v m id arity) :
    RecordResult text domain s v caller pc m site owner work calls b id
      (fun a paid number => AtArguments text domain s v caller pc a site start owner l program
        count addr bytes paid number cur fs live b id arity) := by
  obtain ⟨_, w, t, r, fuel, saved, call, active, number, hit⟩ := out
  have executed := call.toVisitor.select entry (Nat.le_of_eq call.sp.symm) execute code.image
    active number hit fields state.budget
  simp only [Batch.Executed, call.byte,
    show b.toNat = 93 ↔ b = 0x5d from UInt8.toNat_inj (b := 0x5d),
    show b.toNat = 94 ↔ b = 0x5e from UInt8.toNat_inj (b := 0x5e)] at executed
  unfold RecordResult
  dsimp only
  split
  · rename_i batch
    rw [if_pos batch] at executed
    split
    · rename_i empty
      rw [if_pos empty] at executed
      obtain ⟨fail, r, held, zero, back⟩ := executed
      exact ⟨fail, saved.failed code driver ⟨_, _, held, zero, back⟩⟩
    rename_i funded
    rw [if_neg funded, recordUpdate call.machine] at executed
    obtain ⟨writes, charged⟩ := state.charged entry (rfl : v 10 = v 10)
    exact ⟨executed.1, writes.table entry, charged, writes.control entry shared,
      w, t, _, saved.keep (writes.spills entry), call, executed.2⟩
  rename_i notBatch
  rw [if_neg notBatch] at executed
  split
  · rename_i restore
    rw [if_pos restore] at executed
    have after := state.preserve (mask := readLE m 2 (row v id.toNat+24)) entry
    exact ⟨(call.toVisitor.returns (b := id) (m := m) entry).preserved,
      preserveWrites.table, after,
      preserveWrites.control shared state.driver.depth after.driver.depth,
      w, t, _, saved.keep preserveSpills, call, executed⟩
  rename_i direct
  rw [if_neg direct] at executed
  exact ⟨fun _ _ => rfl, state, shared, w, t, _, saved, call, executed⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
