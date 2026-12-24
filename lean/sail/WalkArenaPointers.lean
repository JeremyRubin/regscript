import WalkArenaCursors

/-! Read back both installed pointers and each four-byte cursor age.
  Every cleared age lies inside order, below the register lengths. -/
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

variable {storage : Nat}

structure CursorState (v : Registers) (m : RAM) (workspace count storage : Nat) : Prop where
  ages : readLE m 8 (v 2+9752) = workspace+16
  arena : readLE m 8 (v 2+9768) = storage
  zero : ∀ i, i < count → readLE m 4 (workspace+16+4 * i) = 0

theorem storageRAM.pointers (space : ArenaSpace domain v workspace slots width)
    (small : count ≤ 255) (fits : storage < 2^64) :
    CursorState v (storageRAM v m workspace count storage) workspace count storage := by
  have := space.fits
  have := space.headerSize
  have := space.safe.1
  refine ⟨?_, read_store _ _ _ _ fits, ?_⟩
  · rw [storageRAM, read_disjoint _ _ _ _ _ _ (by omega)]
    refine (read_same _ _ (other := agesRAM v m workspace) ?_).trans (read_store _ _ _ _ (by omega))
    intro k lo hi
    exact if_neg (by omega)
  intro i inside
  have clear : ∀ k, workspace+16+4 * i ≤ k → k < workspace+16+4 * i+4 →
      storageRAM v m workspace count storage k = (0 : UInt8) := by
    intro k lo hi
    rw [storageRAM, store_outside _ _ _ _ _ (by omega), clearedAges, Link.fillBytes, if_pos (by omega)]
    rfl
  exact (read_same _ _ (other := fun _ => 0) clear).trans (by simp [readLE])

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
