import InputPrefixMemoryOutput
import WalkExecCallerBytes

/-! A caller-provided result stays zero while the deque runs. A failed
  allocation writes the workspace error after clearing register lengths.
  Neither operation touches a separate public receipt. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch.Preflight

variable {r w : Registers} {m a : RAM} {base p width owner size : Nat}
  {program : List UInt8} {cost : CSource.Charge.Work}

theorem OutsideOutput.cells {slots : Nat} (safe : OutsideOutput r p (workspaceSize slots width)) :
    OutsideOutput r p (3080+15*width) := by
  unfold OutsideOutput at *
  unfold workspaceSize at safe
  omega

theorem OutsideOutput.header (safe : OutsideOutput r p (3080+15*width)) :
    OutsideOutput r p 3080 := by
  unfold OutsideOutput at *
  omega

theorem ZeroReceipt.execution (zero : ZeroReceipt r m)
    (sp : w 2 = base) (machine : w 10 = base+80) (room : 22576 ≤ base)
    (safe : r 16 = 0 ∨ r 16+20 ≤ base - inputStackDepth ∨ base+512 ≤ r 16)
    (work : OutsideOutput r p (3080+15*width)) (away : size = 0 ∨ OutsideOutput r (bankBase p width owner) size)
    (kept : CallerBytes (dequeView w) p width owner size m a) : ZeroReceipt r a := by
  apply zero.keep
  intro live k lo hi
  have stack : dequeView w 2 = base-22576 := by change w 2-22576 = _; rw [sp]
  have target : dequeView w 10 = base+80 := machine
  unfold OutsideOutput at work away
  exact kept k ⟨by omega, by omega, by omega, by omega⟩ (by omega)

theorem ZeroReceipt.allocation (zero : ZeroReceipt r m)
    (sp : w 2 = base) (machine : w 10 = base+80) (room : 22576 ≤ base)
    (safe : r 16 = 0 ∨ r 16+20 ≤ base - inputStackDepth ∨ base+512 ≤ r 16)
    (work : OutsideOutput r p 3080)
    (writes : LocalWrites (dequeView w) a (arenaReference (dequeView w) w m program cost)) :
    ZeroReceipt r (allocationError (clearLengths a p) p) := by
  have cleared : ZeroReceipt r (clearLengths a p) :=
    zero.execution (width := 0) (owner := 0) (size := 0) sp machine room safe work (.inl rfl)
      (fun _ live _ => live.scanned writes)
  apply cleared.keep
  intro live k lo hi
  unfold OutsideOutput at work
  exact store_outside _ _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
