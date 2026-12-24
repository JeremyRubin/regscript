import WalkExecReservedRun
import WalkExecComplete
import WalkExecCallee
import WalkLoopBudget

/-! Execute any sequence of RES1 and RES2 in main. Each pair of
  bytes costs one unit. An exhausted budget rejects at the next header,
  while a fully funded sequence still checks the stream at the end. -/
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
  | cons {b x : UInt8} {bs : List UInt8} {n : Nat} : IsReserved b → ReservedList bs n → ReservedList (b::x::bs) (n+1)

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
  induction ops generalizing m work calls cur with
  | nil =>
    have size : (cur.rest program).length = cur.len-cur.pos :=
      CSource.Reader.unread_length (walk.2.driver.data.source walk.2.driver.bounds).live
    rw [head, List.length_nil] at size
    have := walk.2.driver.bounds.1
    obtain ⟨a, budget, counters, done⟩ := walk.complete finish entry (by omega) outer stream
    refine ⟨a, by simpa using done, fun _ => ⟨?_, counters⟩⟩
    simpa [bodyCost] using budget
  | @cons b x bs n op _ ih =>
    by_cases empty : work.remaining.toNat = 0
    · have size : (cur.rest program).length = cur.len-cur.pos :=
        CSource.Reader.unread_length (walk.2.driver.data.source walk.2.driver.bounds).live
      rw [head, List.length_cons] at size
      obtain ⟨a, done⟩ := walk.depleted finish debitCode entry (by omega) empty
      exact ⟨a, by simpa [empty] using done, by omega⟩
    obtain ⟨a, same, next⟩ :=
      walk.reservedMain headers layout code handler driver entry space head op empty
    obtain ⟨z, done, budget⟩ := ih next (same.stream entry stream) outer
      (Suspended.rest_after (Suspended.rest_after head))
    have enough : n ≤ (Batch.unitCost work).remaining.toNat ↔ n+1 ≤ work.remaining.toNat := by
      rw [unit_remaining empty]; omega
    refine ⟨z, by simpa only [enough] using done, fun paid => ?_⟩
    have cast : (n+1).toUInt32 = 1+n.toUInt32 := by
      rw [Nat.add_comm]
      exact UInt32.ofNat_add 1 n
    rw [cast, ← UInt32.add_assoc, ← bodyCost.unit]
    exact budget (enough.mpr paid)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
