import WalkExecMoveSpace
import WalkExecVerifyMemory

/-! The policy cell writer may spill below the policy stack and
  change only the destination length and the first payload byte. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {v w t u caller : Registers}
  {text bytes : List Nat} {pc site start addr policy workspace width slots owner count index src : Nat}
  {program bs : List UInt8} {b sel : UInt8} {file : Register → Bytes}
  {cur : Suspended} {fs : List Suspended} {work next : Work} {calls : UInt32}
  {origin size romSize k : Nat}

def CellWrites (v : Registers) (workspace width index : Nat) (a m : RAM) :=
  ∀ k, (k < v 2-768 ∨ v 2-704 ≤ k) →
    (k < workspace+2016+2 * index ∨ workspace+2016+2 * index+2 ≤ k) →
    (k < CellWrite.residentPtr workspace width index ∨
      CellWrite.residentPtr workspace width index + 1 ≤ k) → a k = m k

theorem CellWrites.resident (room : 768 ≤ v 2) (sp : u 2+704 = v 2) :
    CellWrites v workspace width index
      (CellWrite.residentRAM (CellWrite.saved u m) workspace width index src 1) m := by
  intro k outside slot byte
  rw [CellWrite.residentRAM.keep byte slot]
  exact CellWrite.saved.keep (by omega) (by unfold CellWrite.base; omega)

theorem CellWrites.keep (same : CellWrites v workspace width index a m)
    (small : index < 15) (positive : 0 < width)
    (stack : k < v 2-768 ∨ v 2-704 ≤ k)
    (lengths : k < workspace+2016 ∨ workspace+2046 ≤ k)
    (payload : k < workspace+4080 ∨ workspace+4080+15*width ≤ k) : a k = m k := by
  have bound := CellWrite.residentBound (width := width) small
  exact same k stack (by omega) (by unfold CellWrite.residentPtr; omega)

theorem CellWrites.stack (same : CellWrites v workspace width index a m)
    (small : index < 15) (arena : ArenaSpace domain v workspace slots width)
    (space : MoveSpace domain v origin size romSize workspace width)
    (lo : v 2-704 ≤ k) (hi : k < v 2+22576) : a k = m k := by
  have := space.cells
  have := space.room
  exact same.keep small arena.widthBound.1 (.inr lo) (by omega) (by omega)

theorem CellWrites.machine (same : CellWrites v workspace width index a m)
    (small : index < 15) (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller pc)
    (lo : v 10 ≤ k) (hi : k < v 10+360) : a k = m k := by
  have gap := arena.safe.2
  unfold workspaceSize at gap
  have := entry.machine
  have := entry.high
  have := entry.top
  exact same.keep small arena.widthBound.1 (by omega) (by omega) (by omega)

theorem CellWrites.spills (same : CellWrites v workspace width index a m)
    (small : index < 15) (arena : ArenaSpace domain v workspace slots width)
    (space : MoveSpace domain v origin size romSize workspace width) : WalkSpills v a m := by
  intro k saved
  exact same.stack small arena space (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
