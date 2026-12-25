import InputSetupMemory
import InputDebitFields
import WalkExecAllSighashCache

/-! The caller's verifier table is stored separately from the receipt.
  The packed doubleword at frame offset 392 sets the two 32-bit curve
  fields. Both descriptor words retain their cleared values. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure ServiceFields (domain : Nat → Prop) (v : Registers) (m : RAM) (env : Nat) : Prop where
  table : readLE m 8 (v 10+8) = env
  curve : Link.Curve domain m (v 10+328) (.named 1)
  cache : WalkBatch.Preflight.Replay.SighashCache domain v m
    WalkBatch.Preflight.Replay.SighashCache.empty

variable {domain : Nat → Prop} {v caller : Registers} {a m : RAM} {ticks : UInt32}
  {base p env stream len wire bytes pc : Nat}

private theorem packedCurve {i : Nat} (both : readLE m 8 i = 33*2^33+1) :
    readLE m 4 i = 1 ∧ readLE m 4 (i+4) = 66 := by
  have split : readLE m 8 i = readLE m 4 i + readLE m 4 (i+4)*2^32 := by
    simp only [readLE, Nat.add_assoc, Nat.reduceAdd]
    omega
  have := read_fits m 4 i
  omega

theorem debitRAM.services (stack : Stack domain base caller pc m)
    (eq : a = setupRAM m base p env stream len wire bytes ticks)
    (fits : env < 2^64) (machine : v 10 = base+64) :
    ServiceFields domain v (debitRAM a base bytes ticks) env := by
  have := stack.top
  have := stack.room
  have both : readLE (debitRAM a base bytes ticks) 8 (base+392) = 33*2^33+1 := by
    rw [debitRAM.read 8 392 (by decide), eq]
    simp (disch := omega) only [setupRAM, machineRAM, Verifier.read_disjoint, read_store]
  have zero (k : Nat) (lo : 400 ≤ k) (hi : k ≤ 408) :
      readLE (debitRAM a base bytes ticks) 8 (base+k) = 0 := by
    rw [debitRAM.read 8 k (by omega), eq]
    simp (disch := omega) only [setupRAM, machineRAM, Verifier.read_disjoint]
    exact (read_same _ _ (other := fun _ => 0) (fun i _ _ => if_pos (by omega))).trans rfl
  obtain ⟨id, width⟩ := packedCurve both
  refine ⟨?_, ?_, debitRAM.sighashCache stack eq machine⟩
  · rw [machine, show base+64+8 = base+72 by omega, debitRAM.read 8 72 (by decide), eq]
    simp (disch := omega) only [setupRAM, machineRAM, Verifier.read_disjoint, read_store]
  rw [machine]
  exact ⟨fun i lo hi => stack.mapped i (by omega) (by omega), by omega, width,
    id, zero 400 (by decide) (by decide), zero 408 (by decide) (by decide)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
