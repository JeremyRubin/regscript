import WalkExecOperands

/-! Execute the first literal of a nonempty operand list and return
  through owner cleanup if either ULEB is malformed. -/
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
variable {id arity : UInt8} {len mask : Nat} {peak : RoutineDepth.Frames}
variable {reader take writePC backPC : Nat} {tail rest : List UInt8}

open ReleaseBatch

def MalformedWords (bs : List UInt8) :=
  u32 bs = none ∨ ∃ source tail, u32 bs = some (source,tail) ∧ u32 tail = none

theorem AtArguments.malformed
    (args : AtArguments text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live b id arity)
    (entry : DequeCaller domain v caller pc) (code : Batch.ArgumentCode text l reader take)
    (layout : Layout text start l) (driver : DriverCode text site start l)
    (positive : arity.toNat ≠ 0) (bad : MalformedWords (cur.rest program)) :
    (∀ cursors, readArg cursors (cur.rest program) = none) ∧
      ∃ a, VisitWrites v a m ∧ ThroughFree text domain s v caller pc a site owner false := by
  obtain ⟨a, w, t, fuel, writes, saved, _, _, pair⟩ := args.words entry code positive
  have finish {pos k : Nat}
      (fail : Batch.malformed text domain s (callee start t) (start+277) k pos a (cur.rest program)) :
      (∀ cursors, readArg cursors (cur.rest program) = none) ∧
        ∃ a, VisitWrites v a m ∧ ThroughFree text domain s v caller pc a site owner false := by
    obtain ⟨none, _, _, held, zero, back⟩ := fail
    exact ⟨none, a, writes, saved.failed layout driver ⟨_, _, held, zero, back⟩⟩
  rcases bad with first|⟨source, tail, first, second⟩
  · rw [Batch.PairResult, first] at pair
    exact finish pair
  rw [Batch.PairResult, first] at pair
  obtain ⟨_, result⟩ := pair
  rw [second] at result
  exact finish result

theorem AtArguments.literal
    (args : AtArguments text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live b id arity)
    (entry : DequeCaller domain v caller pc) (code : Batch.ArgumentCode text l reader take)
    (pay : Batch.Payment (loadLinked text 0) l writePC) (positive : arity.toNat ≠ 0)
    (first : u32 (cur.rest program) = some (0,tail)) (second : u32 tail = some (n,rest)) :
    (∀ cursors, readArg cursors (cur.rest program) = if n ≤ 520 ∧ n ≤ rest.length then
      some (.literal (rest.take n), rest.drop n) else none) ∧
    ∃ a w t, VisitWrites v a m ∧ WalkCaller domain v w t caller pc a site owner ∧
      DirectCall v (callee start t) start b ∧
      Batch.PaidLiteral text domain s l writePC (callee start t) (start+277) (poolBase v)
        0 (row v id.toNat) (caller 11+cur.first) cur.len n a rest work := by
  have pool := args.1.driver.data.pool
  obtain ⟨a, w, t, fuel, writes, saved, call, meter, pair⟩ := args.words entry code positive
  obtain ⟨parsed, out⟩ := pair.payLiteral code pay (call.call entry pool).stack call.mode
    (by decide) meter first second
  exact ⟨parsed, a, w, t, writes, saved, call, out⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
