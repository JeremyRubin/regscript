import InputServiceTable
import WalkExecAllTransactionData

/-! Carry the actual transaction spans through initialization, stack
  writes and either form of allocation to the opcode proofs. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

open Verifier

set_option maxRecDepth 1200
set_option maxHeartbeats 400000

open Verifier.Pooled WalkBatch.Preflight WalkBatch.Preflight.Replay

/-- A successful lookup returns a caller-owned span. Different selectors
    may share read-only bytes, including the same authenticated path. -/
def TransactionValues (domain : Nat → Prop) (base p slots width : Nat) (m : RAM)
    (svc : Link.Services) (valueAt : Nat → Nat → Nat) :=
  ∀ field idx bs, svc.transaction.value field idx = some bs →
    let start := valueAt field idx
    SourceOp.Borrow domain m start bs ∧ OutsideInput base start bs.length ∧
      AwayFromWorkspace p slots width start bs.length

def TransactionFresh (valueAt : Nat → Nat → Nat) (svc : Link.Services) (size owner : Nat) :=
  ∀ field idx bs, svc.transaction.value field idx = some bs →
    valueAt field idx+bs.length ≤ owner ∨ owner+size ≤ valueAt field idx

def TransactionOutside (r : Registers) (svc : Link.Services) (valueAt : Nat → Nat → Nat) :=
  ∀ field idx bs, svc.transaction.value field idx = some bs →
    OutsideOutput r (valueAt field idx) bs.length

structure ServiceInput (domain : Nat → Prop) (base p slots width table : Nat) (m : RAM)
    (svc : Link.Services) (valueAt : Nat → Nat → Nat) : Prop where
  table : CallbackTable domain base p slots width table m svc
  sha : svc.context.sha256 = Hash.sha256
  values : TransactionValues domain base p slots width m svc valueAt

variable {domain : Nat → Prop} {m a : RAM} {r : Registers}
  {base p slots width table storage : Nat} {svc : Link.Services} {valueAt : Nat → Nat → Nat}

theorem ServiceInput.initialize
    (h : ServiceInput domain base (r 10) slots width table m svc valueAt)
    (top : base+464 = frame r) (out : OutsideOutput r table 88)
    (safe : TransactionOutside r svc valueAt) :
    ServiceInput domain base (r 10) slots width table (initialized m r) svc valueAt := by
  refine ⟨h.table.initialize top out, h.sha, ?_⟩
  intro field idx bs hit
  obtain ⟨span, stack, work⟩ := h.values field idx bs hit
  refine ⟨span.keep ?_, stack, work⟩
  have away := safe field idx bs hit
  unfold OutsideInput at stack
  unfold AwayFromWorkspace workspaceSize at work
  unfold OutsideOutput at away
  exact fun i lo hi => initialized_keep r m i (by omega) (by omega) (by omega)

theorem ServiceInput.afterReservation
    (h : ServiceInput domain base p slots width table m svc valueAt)
    (same : ∀ k, (k < base-160 ∨ base+464 ≤ k) → a k = m k) :
    ServiceInput domain base p slots width table a svc valueAt := by
  refine ⟨h.table.afterReservation same, h.sha, ?_⟩
  intro field idx bs hit
  obtain ⟨span, stack, work⟩ := h.values field idx bs hit
  refine ⟨span.keep ?_, stack, work⟩
  unfold OutsideInput at stack
  exact fun i lo hi => same i (by omega)

theorem ServiceInput.keep (h : ServiceInput domain base p slots width table m svc valueAt)
    (same : FrameWrites base a m) : ServiceInput domain base p slots width table a svc valueAt :=
  h.afterReservation fun i outside => same i (by omega)

theorem TransactionValues.installed {e : Main}
    (h : TransactionValues e.domain base e.workspace slots e.width e.initial svc valueAt)
    (stack : e.v 2 = base-22576) (machine : e.v 10 = base+80)
    (room : 22576 ≤ base)
    (plan : BankPlan e.domain e.v e.dir (e.caller 11) e.program.length e.addr e.bytes.length
      e.workspace slots e.width e.owner storage)
    (fresh : e.owner ≠ 0 → TransactionFresh valueAt svc (storageBytes e.dir) e.owner) :
    TransactionData e svc := by
  intro field idx bs hit
  obtain ⟨span, outside, work⟩ := h field idx bs hit
  refine ⟨valueAt field idx, span, ?_⟩
  unfold OutsideInput at outside
  unfold AwayFromWorkspace workspaceSize at work
  intro i lo hi
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
  unfold bankBase
  split
  · rename_i resident
    rw [resident] at plan
    have fits : storageBytes e.dir ≤ slots*e.width := by
      cases plan with
      | resident capacity => exact capacity
      | allocated nonzero _ => exact (nonzero rfl).elim
    unfold residentBase
    omega
  rename_i allocated
  have := fresh allocated field idx bs hit
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
