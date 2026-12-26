import WalkExecArgInit

/-! Extract the two zero halfwords, read back the shadow pointer and
  establish the empty live register file without assumptions on
  shadow payload bytes or unused workspace capacity. -/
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

theorem EmptyRegisters.flags (empty : EmptyRegisters v m workspace width) :
    readLE m 2 (v 2+10056) = 0 ∧ readLE m 2 (v 2+10058) = 0 := by
  have eq := empty.masks
  rw [show v 2+10058 = v 2+10056+1+1 from rfl]
  simp only [readLE] at eq ⊢
  constructor <;> omega

theorem EmptyRegisters.visible (empty : EmptyRegisters v m workspace width) :
    RegisterView v m workspace width (fun _ => []) := by
  have clean : ∀ i, dirtyBit v m i = false := by
    intro i
    simp [dirtyBit, empty.flags.2]
  refine ⟨fun r _ => clean r.val, ?_⟩
  intro r
  rw [clean]
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · simp only [regLength, Bool.false_eq_true, ↓reduceIte, readLE, List.length_nil]
    rw [empty.lengths _ (by omega) (by omega), empty.lengths _ (by omega) (by omega)]
    rfl
  intro i b found
  simp at found

theorem firstRAM.shadowPtr (entry : DequeCaller domain v caller pc) :
    readLE (firstRAM v m workspace count storage p n) 8 (v 2+10048) = v 2+10560 := by
  have := entry.top
  have := entry.fits 2
  rw [firstRAM, execRAM, initReader, show execView v 12 = v 2+10088 from rfl, mainPointers]
  iterate 6 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ (by omega)

theorem EmptyRegisters.ready (empty : EmptyRegisters v m workspace width)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (small : count ≤ 255)
    (pool : readLE (firstRAM v m workspace count storage p n) 8 (v 10+344) = poolBase v) :
    let a := firstRAM v m workspace count storage p n
    CallRegisters v a workspace width (fun _ => []) ∧
      readLE a 2 (v 2+10056) = 0 ∧ readLE a 2 (v 2+10058) = 0 := by
  have init := empty.initialize (storage := storage) (p := p) (n := n) entry space small
  exact ⟨⟨⟨pool, firstRAM.shadowPtr entry, init.pointer, init.size⟩, init.visible⟩, init.flags⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
