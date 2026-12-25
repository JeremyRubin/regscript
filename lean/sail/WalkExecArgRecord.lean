import WalkExecArgHeader

/-! Transfer the visible file and the remaining work to argument
  entry. BATCH pays for the extra dispatch at this point, while
  RESTORE sets the mask selected by the descriptor. -/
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
variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st final : ReleaseMachine.State}
variable {first : Nat} {peak : RoutineDepth.Frames} {answer : Option ReleaseMachine.State}
variable {file : Register → Bytes}

def dispatchState (st : ReleaseMachine.State) : ReleaseMachine.State :=
  {st with remaining := st.remaining-1, dispatched := st.dispatched+1}

def recordState (st : ReleaseMachine.State) (b : UInt8) :=
  if b = 0x5d then dispatchState st else st

theorem dispatchState.balance (balance : st.remaining = work.remaining.toNat)
    (funded : work.remaining.toNat ≠ 0) :
    (dispatchState st).remaining = (Batch.unitCost work).remaining.toNat := by
  have fits : (1 : UInt32) ≤ work.remaining := by
    rw [UInt32.le_iff_toNat_le]
    change 1 ≤ work.remaining.toNat
    omega
  change st.remaining-1 = (work.remaining-1).toNat
  rw [balance, UInt32.toNat_sub_of_le _ _ fits]
  rfl

theorem RecordResult.withRegisters {post nextPost : RAM → Work → UInt32 → Prop}
    (out : RecordResult text domain s v caller pc m site owner work calls b id post)
    (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (regs : CallRegisters v m workspace width st.registers)
    (clear : b = 0x5e → ∀ r : Register, dirtyBit v m r.val = false)
    (balance : st.remaining = work.remaining.toNat)
    (step : ∀ a (paid : Work) number, TableIntact v a m →
      CallRegisters v a workspace width (recordState st b).registers →
      (recordState st b).remaining = paid.remaining.toNat →
      post a paid number → nextPost a paid number) :
    RecordResult text domain s v caller pc m site owner work calls b id nextPost := by
  unfold RecordResult at *
  dsimp only at out ⊢
  split
  · rename_i batch
    rw [if_pos batch] at out
    split
    · rename_i empty
      rw [if_pos empty] at out
      exact out
    rename_i paid
    rw [if_neg paid] at out
    refine ⟨out.1, out.2.1, step _ _ _ out.2.1 ?_ ?_ out.2.2⟩
    · rw [recordState, if_pos batch]
      exact regs.keep (.charge rfl) entry space
    rw [recordState, if_pos batch]
    exact dispatchState.balance balance paid
  rename_i direct
  rw [if_neg direct] at out
  split
  · rename_i restore
    rw [if_pos restore] at out
    refine ⟨out.1, out.2.1, step _ _ _ out.2.1 ?_ ?_ out.2.2⟩
    · rw [recordState, if_neg direct]
      exact regs.preserved entry space.toRegisterSpace (clear restore)
    rw [recordState, if_neg direct]
    exact balance
  rename_i clobber
  rw [if_neg clobber] at out
  exact ⟨out.1, step _ _ _ out.1 (by rw [recordState, if_neg direct]; exact regs)
    (by rw [recordState, if_neg direct]; exact balance) out.2⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
