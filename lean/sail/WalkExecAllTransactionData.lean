import WalkExecAllServiceView
import ExecExtensionTable

/-! The callback returns a borrowed input span. A transaction value
  is available at the same address after any instruction because
  the interpreter reserves its live bytes for the caller. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseControl Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

def TransactionSpan (e : Main) (p : Nat) (bs : Bytes) :=
  ∀ i, p ≤ i → i < p + bs.length → CallerByte e.v e.workspace e.width i ∧
    (i < bankBase e.workspace e.width e.owner ∨
      bankBase e.workspace e.width e.owner + storageBytes e.dir ≤ i)

def TransactionData (e : Main) (svc : Link.Services) :=
  ∀ field idx bs, svc.transaction.value field idx = some bs →
    ∃ ptr, SourceOp.Borrow e.domain e.initial ptr bs ∧ TransactionSpan e ptr bs

variable {e : Main} {svc : Link.Services} {m : RAM} {machine lo hi table : Nat}

theorem TransactionData.current (data : TransactionData e svc)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m)
    (field idx : Nat) (bs : Bytes) (hit : svc.transaction.value field idx = some bs) :
    ∃ p, SourceOp.Borrow e.domain m p bs ∧ TransactionSpan e p bs := by
  obtain ⟨p, span, safe⟩ := data field idx bs hit
  exact ⟨p, span.keep fun i l h => kept i (safe i l h).1 (safe i l h).2, safe⟩

theorem TransactionData.storage (data : TransactionData e svc)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m)
    (field idx : Nat) (machineEq : machine = e.v 10)
    (low : e.v 2-execStackDepth ≤ lo) (high : hi ≤ e.v 2+22576) :
    ∃ p, ExtensionOp.Storage e.domain machine lo hi p m (svc.transaction.value field idx) ∧
      ∀ bs, svc.transaction.value field idx = some bs →
        TransactionSpan e p bs ∧ (bs = [] → p = 0) := by
  cases hit : svc.transaction.value field idx with
  | none => exact ⟨0, ⟨fun _ bad => (nomatch bad), fun _ bad => (nomatch bad),
      fun _ bad => (nomatch bad)⟩, fun _ bad => (nomatch bad)⟩
  | some bs =>
    by_cases empty : bs = []
    · subst bs
      refine ⟨0, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro _ equal; cases equal
        exact ⟨by decide, fun i _ lt => by simp at lt, fun i _ found => by simp at found⟩
      · intro _ equal; cases equal; exact .inl (Nat.zero_le _)
      · intro _ equal; cases equal; exact .inl rfl
      intro _ equal; cases equal
      exact ⟨fun i _ lt => by simp at lt, fun _ => rfl⟩
    obtain ⟨p, span, safe⟩ := data.current kept field idx bs hit
    have length := List.length_pos_iff.mpr empty
    have first := (safe p (by omega) (by omega)).1
    refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro _ equal; cases equal; exact span
    · intro _ equal; cases equal
      have := first.stack
      by_cases cross : p+bs.length ≤ e.v 2-execStackDepth
      · omega
      by_cases after : e.v 2+22576 ≤ p
      · omega
      have := (safe (e.v 2-execStackDepth) (by omega) (by omega)).1.stack
      omega
    · intro _ equal; cases equal
      have := first.machine
      unfold SourceOp.MeterClear
      by_cases cross : p+bs.length ≤ e.v 10
      · omega
      by_cases after : e.v 10+352 ≤ p
      · omega
      have := (safe (e.v 10) (by omega) (by omega)).1.machine
      omega
    intro _ equal; cases equal
    exact ⟨safe, fun bad => (empty bad).elim⟩

theorem ServiceTable.transactionView (view : ServiceTable e svc m table)
    (header : readLE m 8 (e.v 10+8) = table) (machineEq : machine = e.v 10) :
    ExtensionOp.Table e.text e.domain svc.transaction machine table m ∧
      (table+88 ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ table) := by
  rw [machineEq]
  refine ⟨⟨header, view.room, view.mapped, view.user, view.transaction,
    view.transactionExternal⟩, ?_⟩
  have := (view.safe table (by omega)).1.stack
  have := (view.safe (table+87) (by omega)).1.stack
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
