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

def workspaceSize (slots width : Nat) := 4080+15*width+slots*width

structure ArenaSpace (domain : Nat → Prop) (v : Registers) (workspace slots width : Nat) : Prop where
  small : slots ≤ 1000
  widthBound : 0 < width ∧ width ≤ 520
  room : workspace+workspaceSize slots width ≤ 2^64
  mapped : Mapped domain (workspaceSize slots width) workspace
  safe : OutsideDeque v workspace (workspaceSize slots width)

structure ArenaHeader (m : RAM) (workspace slots width : Nat) : Prop where
  resident : readLE m 4 (workspace+4052) = 15+slots
  cell : readLE m 4 (workspace+4056) = width

theorem ArenaSpace.headerSize (_space : ArenaSpace domain v workspace slots width) :
    4080 ≤ workspaceSize slots width := by unfold workspaceSize; omega

theorem ArenaSpace.fits (space : ArenaSpace domain v workspace slots width) :
    workspace+4080 ≤ 2^64 := Nat.le_trans (Nat.add_le_add_left space.headerSize _) space.room

theorem ArenaHeader.keep
    (data : ArenaHeader m workspace slots width)
    (same : ∀ k, workspace+4052 ≤ k → k < workspace+4060 → a k = m k) :
    ArenaHeader a workspace slots width :=
  ⟨(read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.resident,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.cell⟩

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
