import WalkExecStoreCell
import WalkExecVerifyRun

/-! A control range containing a literal MOVE also uses the cell
  writer's stack and the register section of the supplied workspace. -/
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
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {l : Site}
  {byte operand source writer cell take reader : Nat}

def StoreWrites (v : Registers) (workspace width : Nat) (a m : RAM) :=
  ∀ k, (k < v 2-execStackDepth ∨ v 2 ≤ k) → (k < v 2+10096 ∨ v 2+10556 ≤ k) →
    (k < v 10+16 ∨ v 10+28 ≤ k) → (k < v 10+64 ∨ v 10+66 ≤ k) →
    (k < workspace+1036 ∨ workspace+1066 ≤ k) →
    (k < workspace+3080 ∨ workspace+3080+15*width ≤ k) → a k = m k

theorem RangeWrites.store (same : RangeWrites v a m) : StoreWrites v workspace width a m :=
  fun k sp pos fee flags _ _ => same k
    (sp.imp_left (fun lt => Nat.lt_of_lt_of_le lt (Nat.sub_le_sub_left (show writerDepth ≤ execStackDepth by decide) (v 2)))) pos fee flags

theorem StoreWrites.trans (last : StoreWrites v workspace width z a)
    (first : StoreWrites v workspace width a m) : StoreWrites v workspace width z m :=
  fun k sp pos fee flags lengths payload =>
    (last k sp pos fee flags lengths payload).trans (first k sp pos fee flags lengths payload)

theorem CellWrites.store (same : CellWrites v workspace width index a m)
    (small : index < 15) : StoreWrites v workspace width a m :=
  fun k sp _ _ _ lengths payload => same.keep small (by omega) lengths payload

theorem StoreWrites.machine (same : StoreWrites v workspace width a m)
    (arena : ArenaSpace domain v workspace slots width) (entry : DequeCaller domain v caller pc)
    (lo : v 10+28 ≤ k) (hi : k < v 10+64) : a k = m k := by
  have gap := arena.safe.2
  unfold workspaceSize at gap
  have := entry.machine
  have := entry.high
  have := entry.top
  exact same k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
