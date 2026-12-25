import WalkExecArgEnter

/-! The header, routine ID and BATCH debit leave storage and both
  masks alone. RESTORE installs a new preservation mask only at
  the outermost level, where the dirty mask has already been cleared. -/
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

def BeforeArgs (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-256 ∨ v 2 ≤ k) → (k < v 2+10104 ∨ v 2+10112 ≤ k) →
    (k < v 10+16 ∨ v 10+28 ≤ k) → a k = m k

theorem BeforeArgs.trans (endStep : BeforeArgs v z a) (first : BeforeArgs v a m) :
    BeforeArgs v z m := fun k sp pos fee => (endStep k sp pos fee).trans (first k sp pos fee)

theorem VisitWrites.before (same : VisitWrites v a m) : BeforeArgs v a m :=
  fun k sp pos _ => same k sp pos

theorem BeforeArgs.charge (same : w 10 = v 10) :
    BeforeArgs v (Batch.update w m work calls) m :=
  fun k _ _ fee => Batch.update_outside _ _ _ _ _ (by rw [same]; exact fee)

structure CallRegisters (v : Registers) (m : RAM) (workspace width : Nat)
    (file : Register → Bytes) : Prop where
  fields : RegisterFields v m workspace width
  view : RegisterView v m workspace width file

theorem BeforeArgs.dirtyWord (same : BeforeArgs v a m) (entry : DequeCaller domain v caller pc) :
    readLE a 2 (v 2+10058) = readLE m 2 (v 2+10058) := by
  have := entry.top
  have := entry.machine
  have := entry.high
  exact read_same _ _ fun k lo hi => same k (by omega) (by omega) (by omega)

theorem CallRegisters.keep {file : Register → Bytes}
    (regs : CallRegisters v m workspace width file)
    (same : BeforeArgs v a m) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len) :
    CallRegisters v a workspace width file := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have := space.machine
  have away := space.away
  unfold OutsideWrite at away
  refine ⟨⟨(read_same _ _ ?_).trans regs.fields.pool, (read_same _ _ ?_).trans regs.fields.shadow,
    (read_same _ _ ?_).trans regs.fields.pointer, (read_same _ _ ?_).trans regs.fields.size⟩,
    regs.view.keep ?_⟩
  · exact fun k lo hi => same k (by omega) (by omega) (by omega)
  · exact fun k lo hi => same k (by omega) (by omega) (by omega)
  · exact fun k lo hi => same k (by omega) (by omega) (by omega)
  · exact fun k lo hi => same k (by omega) (by omega) (by omega)
  exact fun k place => same k (by omega) (by omega) (by omega)

theorem CallRegisters.preserved {file : Register → Bytes}
    (regs : CallRegisters v m workspace width file)
    (entry : DequeCaller domain v caller pc)
    (space : RegisterSpace domain v workspace width)
    (clear : ∀ r : Register, dirtyBit v m r.val = false) :
    CallRegisters v (Batch.preserve (poolBase v) m mask) workspace width file := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have away := space.away
  unfold OutsideWrite at away
  have keep (k : Nat) (out : k < v 2+10056 ∨ v 2+10058 ≤ k) :
      Batch.preserve (poolBase v) m mask k = m k :=
    store_outside _ _ _ _ _ (by unfold poolBase; omega)
  have zero (r : Register) :
      dirtyBit v (Batch.preserve (poolBase v) m mask) r.val = false := by
    unfold dirtyBit
    rw [show readLE (Batch.preserve (poolBase v) m mask) 2 (v 2+10058) =
      readLE m 2 (v 2+10058) from read_same _ _ (fun k lo hi => keep k (by omega))]
    exact clear r
  refine ⟨⟨(read_same _ _ ?_).trans regs.fields.pool, (read_same _ _ ?_).trans regs.fields.shadow,
    (read_same _ _ ?_).trans regs.fields.pointer, (read_same _ _ ?_).trans regs.fields.size⟩,
    ⟨?_, ?_⟩⟩
  · exact fun k lo hi => keep k (by omega)
  · exact fun k lo hi => keep k (by omega)
  · exact fun k lo hi => keep k (by omega)
  · exact fun k lo hi => keep k (by omega)
  · intro r _
    exact zero r
  intro r
  have slot := regs.view.live r
  rw [clear r] at slot
  rw [zero r]
  have size : (file r).length ≤ width := slot.fits
  have := CellWrite.residentBound (width := width) r.isLt
  apply slot.keep
  · intro k lo hi
    simp [regLength] at lo hi
    exact keep k (by omega)
  intro k lo hi
  simp [regBytes, CellWrite.residentPtr] at lo hi
  exact keep k (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
