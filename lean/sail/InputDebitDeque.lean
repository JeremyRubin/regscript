import InputDebitLayout
import WalkExecMoveSpace

/-! Derive the deque's stack, mapped inputs, receipt and policy
  scratch space from the caller's layout after the program debit. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base p wire len fuel slots width addr : Nat} {ticks : UInt32}
  {program : List UInt8} {bytes : List Nat}

variable {caller : Registers} {pc dest : Nat}

private theorem outside {q n : Nat} (room : 23344 ≤ base) (sp : w 2 = base) (machine : w 10 = base+64)
    (away : OutsideInput base q n) : OutsideDeque (dequeView w) q n := by
  unfold OutsideInput at away
  change (q+n ≤ w 2-22576-256 ∨ w 2-22576+22576 ≤ q) ∧
    (q+n ≤ w 10 ∨ w 10+360 ≤ q)
  rw [sp, machine, Nat.sub_add_cancel (by omega : 22576 ≤ base), Nat.sub_sub]
  rcases away with low | high
  · refine ⟨.inl (Nat.le_trans low ?_), .inl (Nat.le_trans low ?_)⟩
    · exact Nat.sub_le_sub_left (by decide : 22576+256 ≤ 23344) base
    exact Nat.le_trans (Nat.sub_le base 23344) (Nat.le_add_right _ _)
  exact ⟨.inr (Nat.le_trans (Nat.le_add_right _ _) high),
    .inr (Nat.le_trans (Nat.add_le_add_left (by decide : 64+360 ≤ 544) base) high)⟩

theorem Layout.space (h : Layout domain base p wire slots width program addr bytes m)
    (sp : w 2 = base) (machine : w 10 = base+64) :
    ArenaSpace domain (dequeView w) p slots width :=
  ⟨h.small, h.widthBound, h.capacity, h.arena, outside h.room sp machine h.gap⟩

theorem Layout.policy (h : Layout domain base p wire slots width program addr bytes m)
    (sp : w 2 = base) :
    PolicySpace domain (dequeView w) wire program.length addr bytes.length := by
  have := h.room
  have safe := h.wireSafe
  have const := h.constants
  unfold OutsideInput at safe
  have pos : dequeView w 2 = base-22576 := by change w 2-22576 = _; rw [sp]
  exact ⟨by omega, fun k lo hi => h.stack k (by omega) (by omega), by omega, by omega⟩

theorem Layout.moveSpace
    (h : Layout domain base p wire slots width program 0x1b078 bytes m)
    (sp : w 2 = base) (arg : w 11 = wire) :
    MoveSpace domain (dequeView w) (w 11) program.length bytes.length p width ∧
      (p+workspaceSize slots width ≤ dequeView w 2-768 ∨ dequeView w 2+22576 ≤ p) := by
  have := h.room
  have safe := h.wireSafe
  have const := h.constants
  have gap := h.gap
  unfold OutsideInput at safe gap
  have pos : dequeView w 2 = base-22576 := by change w 2-22576 = _; rw [sp]
  refine ⟨⟨by omega, fun k lo hi => h.stack k (by omega) (by omega), by omega,
    by omega, ?_⟩, by omega⟩
  unfold workspaceSize at gap
  omega

theorem Layout.deque (h : Layout domain base p wire slots width program addr bytes
      (debitRAM m base program.length ticks))
    (coverage : addr ≤ 0x1b078 ∧ 0x1b29c ≤ addr+bytes.length)
    (stack : Stack domain base caller pc m) (sp : w 2 = base) (machine : w 10 = base+64)
    (fits : ∀ i, w i < 2^64) (link : w 1 = address dest)
    (arg : w 11 = wire) (length : w 12 = program.length)
    (workspace : readLE m 8 (base+64) = p) (enough : Compute.entry program.length ≤ ticks.toNat) :
    DequeInput domain (dequeView w) w dest (debitRAM m base program.length ticks)
      program addr bytes (entryWork program.length ticks) p := by
  have := stack.room
  have := stack.top
  have := h.room
  have pos : dequeView w 2 = base-22576 := by change w 2-22576 = _; rw [sp]
  have call : DequeCaller domain (dequeView w) w dest :=
    ⟨fits, link, by omega, rfl, rfl, by omega, fun k lo hi => h.stack k (by omega) (by omega),
      by omega, by omega, fun k lo hi => stack.mapped k (by omega) (by omega)⟩
  have := h.headerSize
  have := h.capacity
  have cost := debitRAM.work m base enough
  refine ⟨call, length, h.short, arg ▸ h.nonnull, ?_, ?_, ?_, ?_, h.rom, coverage,
    outside h.room sp machine (.inl h.constants), ?_, by omega, ?_, ?_⟩
  · rw [arg]; exact h.endPtr
  · rw [arg]; exact h.mapped
  · rw [arg]; exact h.byte
  · rw [arg]; exact outside h.room sp machine h.wireSafe
  · rw [machine, debitRAM.read 8 64 (by decide), workspace]
  · rw [machine]; exact cost.1
  rw [machine]; exact cost.2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
