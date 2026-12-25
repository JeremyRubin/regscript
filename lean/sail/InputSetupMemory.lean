import InputSetup
import Link.Fill
import RegScript.RV.Verifier.OperandReader

/-! The first two words of Machine are assigned directly. memset covers
  its remaining 344 bytes and leaves the adjacent program spill live. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def clearedRAM (m : RAM) (base : Nat) : RAM :=
  Link.fillBytes m (base+80) 0 344

def machineRAM (m : RAM) (base p env stream len wire bytes : Nat) : RAM :=
  let a := storeLE (clearedRAM m base) 8 (base+64) p
  let a := storeLE a 8 (base+72) env
  let a := storeLE a 8 (base+104) stream
  let a := storeLE a 8 (base+112) len
  let a := storeLE a 2 (base+134) 0xffff
  let a := storeLE a 8 (base+144) wire
  let a := storeLE a 8 (base+152) bytes
  storeLE a 8 (base+392) (33*2^33+1)

def setupRAM (m : RAM) (base p env stream len wire bytes : Nat) (ticks : UInt32) : RAM :=
  storeLE (machineRAM m base p env stream len wire bytes) 4 (base+84) ticks.toNat

variable {m : RAM} {base p env stream len wire bytes : Nat} {ticks : UInt32}

theorem clearedRAM.keep {n ptr : Nat} (away : ptr+n ≤ base+80 ∨ base+424 ≤ ptr) :
    readLE (clearedRAM m base) n ptr = readLE m n ptr :=
  read_same _ _ fun _ _ _ => if_neg (by omega)

private theorem clearedRAM.zero (m : RAM) (base n ptr : Nat)
    (inside : base+80 ≤ ptr ∧ ptr+n ≤ base+424) : readLE (clearedRAM m base) n ptr = 0 := by
  have zeros (k x : Nat) : readLE (fun _ => 0) k x = 0 := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => simp [readLE, ih]
  exact (read_same _ _ (other := fun _ => 0) (fun _ _ _ => if_pos (by omega))).trans (zeros _ _)

theorem machineRAM.keep :
    SetupWrites base (machineRAM m base p env stream len wire bytes) m := by
  intro k away
  unfold machineRAM
  iterate 8 rw [store_outside _ _ _ _ _ (by omega)]
  exact if_neg (by omega)

theorem setupRAM.keep :
    SetupWrites base (setupRAM m base p env stream len wire bytes ticks) m := by
  intro k away
  rw [setupRAM, store_outside _ _ _ _ _ (by omega)]
  exact machineRAM.keep k away

theorem setupRAM.fields (workspace : readLE m 8 (base+32) = p)
    (program : readLE m 8 (base+424) = wire) (fits : len < 2^64) (size : bytes < 2^64) :
    SetupFields (setupRAM m base p env stream len wire bytes ticks) base p wire len bytes ticks := by
  have pf : p < 256^8 := workspace ▸ read_fits m 8 _
  have wf : wire < 256^8 := program ▸ read_fits m 8 _
  have tf : ticks.toNat < 256^4 := ticks.toNat_lt
  refine ⟨(setupRAM.keep.read 8 32 (by decide)).trans workspace, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, (setupRAM.keep.read 8 424 (by decide)).trans program⟩
  all_goals
    simp (disch := omega) only [setupRAM, machineRAM, Verifier.read_disjoint, read_store,
      clearedRAM.zero]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
