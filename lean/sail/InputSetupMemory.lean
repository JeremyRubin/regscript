import InputSetup
import Link.Fill
import RegScript.RV.Verifier.OperandReader

/-! The first two words of Machine are assigned directly. memset covers
  its remaining 336 bytes and leaves the adjacent program spill live. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def clearedRAM (m : RAM) (base : Nat) : RAM :=
  Link.fillBytes m (base+96) 0 336

def setupRAM (m : RAM) (base p env stream len wire bytes : Nat) : RAM :=
  let a := storeLE (clearedRAM m base) 8 (base+152) wire
  let a := storeLE a 8 (base+160) bytes
  let a := storeLE a 8 (base+80) p
  let a := storeLE a 8 (base+88) env
  let a := storeLE a 8 (base+120) stream
  let a := storeLE a 8 (base+128) len
  storeLE a 8 (base+400) (33*2^33+1)

variable {m : RAM} {base p env stream len wire bytes : Nat}

theorem clearedRAM.keep {n ptr : Nat} (away : ptr+n ≤ base+96 ∨ base+432 ≤ ptr) :
    readLE (clearedRAM m base) n ptr = readLE m n ptr :=
  read_same _ _ fun _ _ _ => if_neg (by omega)

private theorem clearedRAM.zero (m : RAM) (base n ptr : Nat)
    (inside : base+96 ≤ ptr ∧ ptr+n ≤ base+432) : readLE (clearedRAM m base) n ptr = 0 := by
  have zeros (k x : Nat) : readLE (fun _ => 0) k x = 0 := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => simp [readLE, ih]
  exact (read_same _ _ (other := fun _ => 0) (fun _ _ _ => if_pos (by omega))).trans (zeros _ _)

theorem setupRAM.keep :
    SetupWrites base (setupRAM m base p env stream len wire bytes) m := by
  intro k away
  unfold setupRAM
  iterate 7 rw [store_outside _ _ _ _ _ (by omega)]
  exact if_neg (by omega)

theorem setupRAM.fields (workspace : readLE m 8 (base+48) = p)
    (program : readLE m 8 (base+432) = wire) (fits : len < 2^64) (size : readLE m 8 (base+24) = bytes) :
    SetupFields (setupRAM m base p env stream len wire bytes) base p wire len bytes := by
  have pf : p < 256^8 := workspace ▸ read_fits m 8 _
  have wf : wire < 256^8 := program ▸ read_fits m 8 _
  have bf : bytes < 256^8 := size ▸ read_fits m 8 _
  refine ⟨(setupRAM.keep.read 8 48 (by decide)).trans workspace, ?_, ?_,
    (setupRAM.keep.read 8 24 (by decide)).trans size, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, (setupRAM.keep.read 8 432 (by decide)).trans program⟩
  all_goals
    simp (disch := omega) only [setupRAM, Verifier.read_disjoint, read_store,
      clearedRAM.zero]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
