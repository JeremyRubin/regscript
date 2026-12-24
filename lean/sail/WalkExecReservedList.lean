import WalkExecUnread
import WalkExecComplete
import WalkExecCallee
import WalkLoopBudget

/-! Execute RES1 and RES2 in any active range. Each pair of bytes
  costs one unit. Stop before the driver can pop a caller. In main,
  a fully funded sequence still checks the stream at the end. -/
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
variable {n : Nat}

inductive ReservedList : List UInt8 → Nat → Prop where
  | nil : ReservedList [] 0
  | cons {b x : UInt8} {bs : List UInt8} {n : Nat} :
      IsReserved b → ReservedList bs n → ReservedList (b::x::bs) (n+1)

theorem bodyCost.unit (work : Work) (n : Nat) :
    bodyCost (Batch.unitCost work) n = bodyCost work (n+1) := by
  have cast : (n+1).toUInt32 = 1+n.toUInt32 := by
    rw [Nat.add_comm]
    exact UInt32.ofNat_add 1 n
  unfold bodyCost Batch.unitCost
  rw [cast, UInt32.add_assoc]
  congr 1
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.sub_sub]

theorem ReservedList.size (ops : ReservedList bs n) : bs.length = 2*n := by
  induction ops with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons]; omega

theorem AtWalk.reservedRange
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (headers : Headers text bytes addr start) (layout : Layout text start l)
    (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (driver : DriverCode text site start l)
    (finish : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (head : cur.rest program = bs) (ops : ReservedList bs n) (positive : n ≠ 0) :
    if n ≤ work.remaining.toNat then
      ∃ a, ReadStep v a m ∧ AtLoop text domain s v caller pc a site owner ∧
        ExecutionState domain v a (caller 11) program count addr bytes
          (bodyCost work n) (calls+n.toUInt32) {cur with pos := cur.len} fs
    else ∃ a, ThroughFree text domain s v caller pc a site owner false := by
  induction ops generalizing m work calls cur with
  | nil => contradiction
  | @cons b x bs n op tail ih =>
    by_cases empty : work.remaining.toNat = 0
    · have size := walk.2.driver.unread
      rw [head, List.length_cons] at size
      rw [if_neg (by omega)]
      obtain ⟨z, _, done⟩ := walk.depleted finish debitCode entry (by omega) empty
      exact ⟨z, done⟩
    obtain ⟨a, same, loop, state⟩ :=
      walk.reserved headers layout code handler driver entry space head op empty
    have suffix := Suspended.rest_after (Suspended.rest_after head)
    have len := state.driver.unread
    rw [suffix, tail.size] at len
    let f := (cur.afterId program).afterId program
    change 2*n = f.len-f.pos at len
    by_cases last : n = 0
    · subst n
      have bound : f.pos ≤ f.len := state.driver.bounds.1
      have eq : f = {cur with pos := cur.len} := by
        have pos : f.pos = f.len := by omega
        exact congrArg (fun j => {f with pos := j}) pos
      rw [if_pos (by omega)]
      exact ⟨a, same, loop, eq ▸ (show ExecutionState domain v a (caller 11) program count
        addr bytes (bodyCost work 1) (calls+1) f fs from state)⟩
    have more : f.pos < f.len := by omega
    have next := ih (loop.unread driver entry state more) suffix last
    have enough : n ≤ (Batch.unitCost work).remaining.toNat ↔ n+1 ≤ work.remaining.toNat := by
      rw [unit_remaining empty]; omega
    split
    · rename_i paid
      rw [if_pos (enough.mpr paid)] at next
      obtain ⟨z, writes, done, result⟩ := next
      have cast : (n+1).toUInt32 = 1+n.toUInt32 := by
        rw [Nat.add_comm]
        exact UInt32.ofNat_add 1 n
      rw [cast, ← UInt32.add_assoc, ← bodyCost.unit]
      exact ⟨z, writes.trans same, done, result⟩
    rename_i failed
    rw [if_neg (mt enough.mp failed)] at next
    exact next

def ReservedResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc site owner : Nat) (work : Work) (calls : UInt32) (length pos n : Nat) :=
  ∃ a, ThroughFree text domain s v caller pc a site owner
      (decide (n ≤ work.remaining.toNat ∧ pos = length)) ∧
    (n ≤ work.remaining.toNat →
      ExecBudget v a (bodyCost work n) (calls+n.toUInt32) ∧ StreamCounters v a length pos)

theorem AtWalk.reservedList
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur [])
    (headers : Headers text bytes addr start) (layout : Layout text start l)
    (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (driver : DriverCode text site start l)
    (finish : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (stream : StreamCounters v m length pos) (outer : cur.depth = 0)
    (head : cur.rest program = bs) (ops : ReservedList bs n) :
    ReservedResult text domain s v caller pc site owner work calls length pos n := by
  by_cases zero : n = 0
  · subst n
    have size := walk.2.driver.unread
    rw [head, ops.size] at size
    have := walk.2.driver.bounds.1
    obtain ⟨a, budget, counters, _, done⟩ := walk.complete finish entry (by omega) outer stream
    refine ⟨a, by simpa using done, fun _ => ⟨?_, counters⟩⟩
    simpa [bodyCost] using budget
  have run := walk.reservedRange headers layout code handler driver finish debitCode entry space
    head ops zero
  split at run
  · rename_i funded
    obtain ⟨a, same, loop, state⟩ := run
    have next : AtWalk text domain s v caller pc a site start owner program count addr bytes
        (bodyCost work n) (calls+n.toUInt32) {cur with pos := cur.len} [] :=
      ⟨loop.noCalls driver.entry driver.image entry state.driver.stack.count, state⟩
    obtain ⟨z, budget, counters, _, done⟩ :=
      next.complete finish entry rfl outer (same.stream entry stream)
    exact ⟨z, by simpa [funded] using done, fun _ => ⟨budget, counters⟩⟩
  rename_i unpaid
  obtain ⟨a, done⟩ := run
  exact ⟨a, by simpa [unpaid] using done, fun h => (unpaid h).elim⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
