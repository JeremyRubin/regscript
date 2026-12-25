import WalkExecRegisterKeep

/-! Refine one completed local write to the release machine's update of
  a single register. Shadow and workspace storage share this result. -/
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
variable {file : Register → Bytes} {i j src : Nat} {flag : Bool}

theorem LiteralAt.saved (input : LiteralAt m src value) (source : WriteSource domain v src value.length)
    (visit : Writer v w) (space : WriteSpace domain v) (sp : t 2+176 = w 2) :
    LiteralAt (CellWrite.saved t m) src value := by
  apply input.keep
  intro k lo hi
  obtain ⟨_, _, away⟩ := source (by omega)
  have := visit.stack
  have := visit.low
  have := space.room
  unfold OutsideWrite at away
  exact CellWrite.saved.keep (by omega) (by unfold CellWrite.base; omega)

theorem RegisterView.cellWrite (view : RegisterView v m workspace width file)
    (area : CellArea v t workspace width) (copied : LiteralAt (CellWrite.saved t m) src value)
    (small : index < 15) (bound : value.length ≤ 520)
    (fits : ordinarySlot v m index → value.length ≤ width) :
    RegisterView v (registerRAM v t m workspace width index src value.length) workspace width
      (fun r => if r.val = index then value else file r) := by
  have mask := area.maskEq (p := src) small bound fits
  have dirtyEq := fun i => area.dirtyAfter (p := src) (i := i) small bound fits
  constructor
  · intro r ordinary
    have old : ordinarySlot v m r.val := by
      unfold ordinarySlot at ordinary
      rwa [mask] at ordinary
    rw [dirtyEq, view.clean r old]
    split
    · rfl
    rename_i special
    have ne : r.val ≠ index := by rintro rfl; exact special old
    simp [ne]
  intro r
  rw [dirtyEq]
  by_cases dst : r.val = index
  · subst index
    rw [if_pos rfl]
    by_cases localSlot : ordinarySlot v m r.val
    · rw [if_pos localSlot, view.clean r localSlot, registerRAM, if_pos localSlot]
      refine ⟨fits localSlot, CellWrite.residentRAM.length bound, copied.copy ?_⟩
      intro i inside
      change CellWrite.residentRAM _ _ _ _ _ _ (CellWrite.residentPtr workspace width r.val + i) = _
      unfold CellWrite.residentRAM CellWrite.setLength
      rw [store_outside _ _ _ _ _ (by unfold CellWrite.residentPtr; omega)]
      exact Link.moveBytes.read _ inside
    rw [if_neg localSlot, registerRAM, if_neg localSlot]
    have apart : v 2+10560+7830 ≤ poolBase v+1874 ∨ poolBase v+1876 ≤ v 2+10560 :=
      .inr (by unfold poolBase; omega)
    simp only [decide_true, Bool.or_true]
    exact ⟨bound, CellWrite.shadowRAM.length small bound apart,
      copied.copy (CellWrite.shadowRAM.bytes small bound apart)⟩
  rw [if_neg dst]
  have same := (view.live r).other (p := src) area small bound fits r.isLt dst
  simpa [dst] using same

theorem RegisterView.updated (view : RegisterView v m workspace width file)
    (visit : Writer v w) (_entry : DequeCaller domain v caller pc)
    (space : RegisterSpace domain v workspace width) (sp : t 2+176 = w 2)
    (input : LiteralAt m src value) (source : WriteSource domain v src value.length)
    (small : index < 15) (bound : value.length ≤ 520)
    (fits : ordinarySlot v m index → value.length ≤ width) :
    RegisterView v (registerRAM v t m workspace width index src value.length) workspace width
      (fun r => if r.val = index then value else file r) := by
  exact view.cellWrite (visit.cellArea space sp) (input.saved source visit space.toWriteSpace sp)
    small bound fits

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
