import WalkExecArgParse

/-! From any live iteration, read a literal selected by the release
  parser, identify its bytes and follow either branch of payment. -/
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

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch

def LiteralAt (m : RAM) (p : Nat) (value : Bytes) :=
  ∀ i b, value[i]? = some b → readLE m 1 (p + i) = b.toNat

theorem LiteralAt.keep (h : LiteralAt m p value)
    (same : ∀ k, p ≤ k → k < p+value.length → a k = m k) : LiteralAt a p value := by
  intro i b found
  have := (List.getElem?_eq_some_iff.mp found).choose
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h i b found)

theorem Writer.visitorStack (visit : Writer v w) (entry : DequeCaller domain v caller pc) :
    Mapped domain 176 (Batch.base w) := by
  have := visit.stack
  have := visit.low
  have := entry.low
  unfold Batch.base
  exact fun k lo hi => entry.stack k (by omega) (by omega)

theorem Writer.literalAt (visit : Writer v w)
    (space : ArgSpace domain v workspace width p len)
    (input : Batch.Operands domain w (poolBase v) p len m bs)
    (inside : value.length ≤ bs.length) (valueEq : value = bs.take value.length)
    (writes : ArgWrites v w workspace width a m) :
    LiteralAt a (RVReader.borrowed p (len-bs.length)) value := by
  intro i b found
  have := input.reader.remaining
  have := input.reader.range
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  rw [valueEq, List.getElem?_take, if_pos lt] at found
  rw [RVReader.borrowed, if_neg space.nonnull, Nat.mod_eq_of_lt (by omega)]
  exact (read_same _ _ (fun k lo hi => writes.operands visit space k (by omega) (by omega))).trans
    (input.reader.bytes i b found)

theorem Writer.readLiteral (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (mem : ArgMemory domain v w m workspace width p len id arity work calls bs)
    (code : WriteCode text l writePC cell) (ops : Batch.ArgumentCode text l reader take)
    (iter : Batch.Iteration text domain s l w backPC (poolBase v) (row v id.toNat)
      fuel (remaining+1) arity t m)
    (read : readArg cursors bs = some (.literal value, rest)) :
    ∃ a src, ArgWrites v w workspace width a m ∧ VisitWrites v a m ∧
      ArgMemory domain v w a workspace width p len id arity work calls rest ∧
      value.length ≤ 520 ∧ WriteSource domain v src value.length ∧
      (∀ next, LiteralAt (receipt w a next) src value) ∧
      Batch.PaymentResult text domain s l writePC w backPC (poolBase v) (t 22) (row v id.toNat)
        src value.length a work := by
  obtain ⟨tail, wire, first, second, small, inside, valueEq, after⟩ :=
    Preflight.readLiteral read
  have hit := iter.hit
  rw [if_neg (by omega)] at hit
  obtain ⟨a, pair, keep⟩ := ops.words.run ops.uleb ops.ids ops.pop hit iter.live mem.input
  rw [iter.location] at pair
  have prev : ArgWrites v w workspace width a m := .words visit space.toWriteSpace keep
  have := entry.top
  have := entry.machine
  have := entry.high
  have := visit.stack
  have := visit.reader
  have := entry.low
  have machine : ∀ k, v 10 ≤ k → k < v 10+360 → a k = m k :=
    fun k lo hi => keep k (by omega) (by unfold Batch.base; omega)
  have idx := iter.index
  have := arity.toNat_lt
  obtain ⟨_, paid⟩ := pair.payLiteral ops code.payment (visit.visitorStack entry) visit.mode
    (by omega) (visit.receipt entry (mem.budget.keep machine)) first second
  rw [Batch.PairResult, first] at pair
  obtain ⟨_, pair⟩ := pair
  rw [second] at pair
  have input := pair.2.1
  rw [Batch.PaidLiteral, if_pos (And.intro small inside)] at paid
  obtain ⟨consumed, payment⟩ := paid
  have span : ArgWrites v w workspace width (Batch.subspan w p len value.length wire a) a :=
    .span visit space.toWriteSpace
  rw [after]
  refine ⟨_, _, span.trans prev, ?_, mem.taken visit entry space (span.trans prev) ?_ consumed,
    small, space.source mem.input input.reader.remaining inside,
    fun _ => visit.literalAt space input inside valueEq ((ArgWrites.charge visit).trans span), payment⟩
  · intro k region pos
    have := visit.low
    exact (Batch.subspan_outside _ _ _ _ _ _ _ (by omega) (by unfold Batch.base; omega)).trans
      (keep k (by omega) (by unfold Batch.base; omega))
  intro k lo hi
  exact (Batch.subspan_outside _ _ _ _ _ _ _ (by omega)
    (by unfold Batch.base; omega)).trans (machine k lo hi)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
