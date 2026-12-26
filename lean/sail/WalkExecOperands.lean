import WalkExecRecord
import BatchPaymentLiteral

/-! Read a positive-arity record's two ULEB operands at the active
  driver cursor. Only the cursor and the visitor's local word slots
  may change, including on truncated operands. -/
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

theorem Visitor.operands (visit : Visitor v w) (entry : DequeCaller domain v caller pc)
    (space : v 2 ≤ w 2+112) (state : DriverState domain v m origin program count cur fs) :
    Batch.Operands domain w (poolBase v) (origin+cur.first) cur.len m (cur.rest program) := by
  have data := state.data.source state.bounds
  have := data.bytes.outside
  have := data.window
  have := visit.reader
  have := visit.stack
  have := entry.low
  refine ⟨⟨.inr (by omega), ?_, .inr (by unfold poolBase; omega)⟩,
    fun k lo hi => entry.stack k (by omega) (by omega),
    fun k lo hi => data.bytes.mapped k (by omega) (by omega), ?_⟩
  · unfold Batch.base; omega
  rw [visit.reader]
  exact data.operand state.current entry

theorem Visitor.words (visit : Visitor v w) (entry : DequeCaller domain v caller pc)
    (space : v 2 ≤ w 2+112) (state : DriverState domain v m origin program count cur fs)
    (budget : ExecBudget v m work calls) (code : Batch.ArgumentCode text l reader take)
    (args : Batch.Arguments text domain s l w backPC (poolBase v) fuel m (row v id.toNat) arity)
    (positive : arity.toNat ≠ 0) :
    ∃ a, VisitWrites v a m ∧ WalkSpills v a m ∧ Batch.Receipt domain w a work calls ∧
      Batch.PairResult text domain s l w 0 (row v id.toNat) backPC (poolBase v) (origin+cur.first)
        cur.len (fuel+4) a (cur.rest program) := by
  obtain ⟨a, pair, keep⟩ := args.first positive (visit.operands entry space state)
    code.words code.uleb code.ids code.pop
  have := visit.stack
  have := visit.reader
  have := entry.low
  have := visit.receipt entry budget
  unfold Batch.base at keep
  refine ⟨a, ?_, ?_, this.keep ?_, pair⟩
  · exact fun k lo hi => keep k (by omega) (by omega)
  · exact fun k h => keep k (by omega) (by omega)
  unfold Batch.base
  exact fun k sp rd => keep k rd (by omega)

theorem AtArguments.words
    (args : AtArguments text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live b id arity)
    (entry : DequeCaller domain v caller pc) (code : Batch.ArgumentCode text l reader take)
    (positive : arity.toNat ≠ 0) :
    ∃ a w t fuel, VisitWrites v a m ∧ WalkCaller domain v w t caller pc a site owner ∧
      DirectCall v (callee start t) start b ∧ Batch.Receipt domain (callee start t) a work calls ∧
      Batch.PairResult text domain s l (callee start t) 0 (row v id.toNat) (start+277)
        (poolBase v) (caller 11+cur.first) cur.len fuel a (cur.rest program) := by
  obtain ⟨state, _, w, t, fuel, saved, call, inputs⟩ := args
  obtain ⟨a, writes, spills, receipt, pair⟩ := call.toVisitor.words entry
    (Nat.le_of_eq call.sp.symm) state.driver state.budget code inputs positive
  exact ⟨a, w, t, _, writes, saved.keep spills, call, receipt, pair⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
