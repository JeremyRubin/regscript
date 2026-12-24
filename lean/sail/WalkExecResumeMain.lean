import WalkExecResumeBytes
import WalkExecCalleeReplay

/-! A single call with a reserved body can return to more instructions
  in main. Include the guard, both dispatch budgets and the stream. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count first len : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {l : Site} {live peak : RoutineDepth.Frames}
variable {w t r u : Registers} {a : RAM} {kind : UInt8} {bs : List UInt8}
  {policy take fuel : Nat}
variable {x : UInt8} {length pos : Nat}
variable {wire rest : List UInt8} {cost i n j : Nat} {dir : ReleaseControl.Directory}

theorem Entered.finishReserved
    (run : Entered text domain s v caller pc m site start owner l program dir.routines.length addr
      bytes work calls cur [] ⟨0,0⟩ peak b first wire.length)
    (headers : Headers text bytes addr start) (layout : Layout text start l)
    (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (driver : DriverCode text site start l)
    (finish : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (body : (dir.starts.2.zip dir.routines)[i]? = some (first,wire))
    (ops : ReservedList wire n) (tail : cur.rest program = recordTail b rest)
    (suffix : ReservedList rest j) (outer : cur.depth = 0)
    (stream : StreamCounters v m length pos) :
    ∃ a, ThroughFree text domain s v caller pc a site owner
      (decide (Batch.admitted 0 dir.routines.length ⟨0,0⟩ peak ∧
        n+j ≤ work.remaining.toNat ∧ pos = length)) := by
  have result := run.reserved headers layout code handler driver finish debitCode entry space
    (calleeReader.unread parsed body) ops (routine_nonempty parsed body)
  split at result
  · rename_i funded
    obtain ⟨accepted, enough⟩ := funded
    change Batch.admitted 0 dir.routines.length ⟨0,0⟩ peak at accepted
    obtain ⟨f, back, unread, depth⟩ := drive.single tail dir.routines.length first wire.length
    rw [back] at result
    obtain ⟨a, _, kept, _, state, hit⟩ := result
    have next : AtWalk text domain s v caller pc a site start owner program dir.routines.length
        addr bytes (bodyCost work n) (calls+n.toUInt32) f [] := ⟨hit, state⟩
    obtain ⟨z, done, _⟩ := next.reservedList headers layout code handler driver finish debitCode
      entry space (kept stream) (depth.trans outer) unread suffix
    have balance : work.remaining.toNat-n = (bodyCost work n).remaining.toNat :=
      mainState.balance (dir := dir) (stream := []) enough
    have paid : j ≤ (bodyCost work n).remaining.toNat ↔ n+j ≤ work.remaining.toNat := by omega
    exact ⟨z, by simpa only [accepted, true_and, paid] using done⟩
  rename_i rejected
  obtain ⟨a, done⟩ := result
  have failed : ¬ (Batch.admitted 0 dir.routines.length ⟨0,0⟩ peak ∧
      n+j ≤ work.remaining.toNat ∧ pos = length) :=
    fun h => rejected ⟨h.1, Nat.le_trans (Nat.le_add_right _ _) h.2.1⟩
  exact ⟨a, by simpa [failed] using done⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
