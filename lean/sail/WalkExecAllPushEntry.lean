import WalkExecAllPush
import PushSelect

/-! Establish the bank-zero writer's concrete stack frame, pool
  header and data pointers from the live MOVE invariant. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge

variable {e : Main} {lengths storage : Nat} {st : State} {s : Cpu} {a m : RAM}
  {w t u : Registers} {policy push ptr : Nat} {xs : Bytes}

theorem pushStack
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (hit : MoveAtPush e.text e.domain s e.v w t u e.caller e.pc e.site e.owner e.start policy push
      m ptr xs) :
    PushOp.Stack e.domain u (policy+843) := by
  have := space.room
  have := hit.stack
  have sp := hit.inner.sp
  unfold PolicyOp.base at sp
  refine ⟨?_, hit.args.link, by omega, ?_⟩
  · intro i
    by_cases physical : 0 < i ∧ i < 32
    · obtain ⟨_, _, _, ready, _⟩ := hit.hit
      obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
      change word.toNat = u (i-1+1) at eq
      rw [Nat.sub_add_cancel physical.1] at eq
      rw [← eq]
      exact word.isLt
    have quiet : volatile i = false := by simp [volatile]; omega
    have outside : i ∉ PolicyOp.slots.map Prod.fst := by simp [PolicyOp.slots]; omega
    rw [hit.inner.fixed i quiet (by omega) outside]
    exact hit.inner.stack.fits i
  unfold PushOp.base
  exact fun i lo hi => space.mapped i (by omega) (by omega)

theorem Cells.pushPool (cells : Cells e lengths storage st a)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (writes : RangeWrites e.v m a) :
    PushOp.Pool e.domain m (poolBase e.v) st.banks.length ∧
    readLE m 8 (poolBase e.v+1560) = lengths ∧ readLE m 8 (poolBase e.v+1584) = storage := by
  let probe := put e.v 12 (e.v 2-16)
  have := space.room
  have machine : probe 10 = e.v 10 := rfl
  have scratch : e.v 2-writerDepth ≤ probe 12 ∧ probe 12+16 ≤ e.v 2 := by
    change e.v 2-writerDepth ≤ e.v 2-16 ∧ e.v 2-16+16 ≤ e.v 2
    omega
  have memory := cells.banks writes.store (RangeWrites.refl e.v m) machine scratch
  exact ⟨⟨memory.room, memory.mapped, memory.count, memory.bound⟩, memory.table, memory.base⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
