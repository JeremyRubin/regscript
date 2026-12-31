import Libc.Fetch
import InputDebitLayout
import InputPrefixMemory
import WalkExecAllServiceInitial

/-! The opaque context and service pointers come from the original
  verifier table. Keep these slots across pooled setup and across either
  choice of bank storage. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight WalkBatch.Preflight.Replay

structure CallbackTable (domain : Nat → Prop) (base p slots width table : Nat) (m : RAM)
    (svc : Link.Services) : Prop where
  context : PolicyOp.Timelock.Input domain m table svc.context
  room : table+88 ≤ 2^64
  mapped : Mapped domain 88 table
  /-- The caller and the 464-byte entry frame have the same alignment. -/
  aligned : base % 8 = 0
  stack : OutsideInput base table 88
  workspace : AwayFromWorkspace p slots width table 88
  user : readLE m 8 table = svc.user
  sighash : readLE m 8 (table+32) = address svc.sighashPC
  chain : readLE m 8 (table+48) = svc.chainTarget
  digest : readLE m 8 (table+40) = address svc.digestPC
  domain : readLE m 8 (table+56) = address svc.domainPC
  schnorr : readLE m 8 (table+64) = address svc.schnorrPC
  transaction : readLE m 8 (table+80) = address svc.transactionPC
  sighashExternal : Libc.External svc.sighashPC
  chainExternal : ∀ pc, svc.chainPC = some pc → Libc.External pc
  digestExternal : Libc.External svc.digestPC
  domainExternal : Libc.External svc.domainPC
  schnorrExternal : Libc.External svc.schnorrPC
  transactionExternal : Libc.External svc.transactionPC

variable {domain : Nat → Prop} {m a : RAM} {r : Registers}
  {base p slots width table storage : Nat} {svc : Link.Services}

private theorem CallbackTable.preserve (h : CallbackTable domain base p slots width table m svc)
    (same : ∀ i, table ≤ i → i < table+88 → a i = m i) :
    CallbackTable domain base p slots width table a svc := by
  refine { h with
    context := h.context.keep ?_
    user := (read_same _ _ ?_).trans h.user
    sighash := (read_same _ _ ?_).trans h.sighash
    chain := (read_same _ _ ?_).trans h.chain
    digest := (read_same _ _ ?_).trans h.digest
    domain := (read_same _ _ ?_).trans h.domain
    schnorr := (read_same _ _ ?_).trans h.schnorr
    transaction := (read_same _ _ ?_).trans h.transaction }
  all_goals exact fun i lo hi => same i (by omega) (by omega)

theorem CallbackTable.initialize (h : CallbackTable domain base (r 10) slots width table m svc)
    (top : base+464 = frame r) (out : OutsideOutput r table 88) :
    CallbackTable domain base (r 10) slots width table (initialized m r) svc := by
  have stack := h.stack
  have work := h.workspace
  unfold OutsideInput at stack
  unfold AwayFromWorkspace workspaceSize at work
  unfold OutsideOutput at out
  exact h.preserve fun i lo hi => initialized_keep r m i (by omega) (by omega) (by omega)

theorem CallbackTable.keep (h : CallbackTable domain base p slots width table m svc)
    (same : FrameWrites base a m) : CallbackTable domain base p slots width table a svc := by
  have stack := h.stack
  unfold OutsideInput at stack
  exact h.preserve fun i lo hi => same i (by omega)

theorem CallbackTable.afterReservation (h : CallbackTable domain base p slots width table m svc)
    (same : ∀ k, (k < base-160 ∨ base+464 ≤ k) → a k = m k) :
    CallbackTable domain base p slots width table a svc := by
  have stack := h.stack
  unfold OutsideInput at stack
  exact h.preserve fun i lo hi => same i (by omega)

theorem CallbackTable.installed {e : Main}
    (h : CallbackTable e.domain base e.workspace slots e.width table e.initial svc)
    (pointer : readLE e.initial 8 (e.v 10+8) = table)
    (stack : e.v 2 = base-22576) (machine : e.v 10 = base+80)
    (room : 22576 ≤ base) (image : e.text = text)
    (plan : BankPlan e.domain e.v e.dir (e.caller 11) e.program.length e.addr e.bytes.length
      e.workspace slots e.width e.owner storage)
    (fresh : e.owner ≠ 0 → table+88 ≤ e.owner ∨ e.owner+storageBytes e.dir ≤ table) :
    InstalledServices e svc := by
  constructor
  case aligned => have := h.aligned; omega
  case context => rw [pointer]; exact h.context
  rw [pointer]
  refine ⟨h.room, h.mapped, h.user, h.sighash, h.chain, h.digest, h.domain, h.schnorr,
    h.transaction, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image]
    exact h.sighashExternal.afterText
  · rw [image]
    exact fun pc on => (h.chainExternal pc on).afterText
  · rw [image]
    exact h.digestExternal.afterText
  · rw [image]
    exact h.domainExternal.afterText
  · rw [image]
    exact h.schnorrExternal.afterText
  · rw [image]
    exact h.transactionExternal.afterText
  have outside := h.stack
  have work := h.workspace
  unfold OutsideInput at outside
  unfold AwayFromWorkspace workspaceSize at work
  intro i live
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
  have := fresh allocated
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
