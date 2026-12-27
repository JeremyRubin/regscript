import WalkArenaStart

/-! Read the workspace header from the original caller's RAM. Only
  the stack, machine receipt and deque pointer have changed so far.
  The slot argument counts preallocated cells after the registers. -/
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

theorem preflightRAM.keep {k : Nat} (out : k < v 10+16 ∨ v 10+24 ≤ k) :
    preflightRAM v m program work k = m k := by
  unfold preflightRAM
  cases admitHeader program work with
  | none => rfl
  | some triple =>
    obtain ⟨_, _, next⟩ := triple
    dsimp only [receipt]
    iterate 2 rw [store_outside _ _ _ _ _ (by omega)]

theorem ArenaSpace.afterScan (space : ArenaSpace domain v workspace slots width)
    (data : ArenaHeader m workspace slots width)
    (writes : LocalWrites v a (preflightRAM v (dequeInstalled v caller m) program work)) :
    ArenaHeader (clearLengths a workspace) workspace slots width := by
  have := space.headerSize
  have := space.safe.1
  have := space.safe.2
  apply data.keep
  intro k lo hi
  rw [clearLengths, Link.fillBytes, if_neg (by omega), writes k (by omega),
    preflightRAM.keep (by omega), space.safe.keep k (by omega) (by omega)]

theorem DequeInput.afterScan (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (writes : LocalWrites v a (preflightRAM v (dequeInstalled v caller m) program work)) :
    readLE a 8 (v 10) = workspace := by
  have := input.high
  have := input.top
  have := input.machine
  have ptr := input.pointer
  rw [← input.machine] at ptr
  refine (read_same _ _ ?_).trans ptr
  intro k lo hi
  rw [writes k (by omega), preflightRAM.keep (by omega), input.keepMachine (by omega) (by omega)]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
