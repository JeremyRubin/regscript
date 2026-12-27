import SourceBankPlan
import RegScript.ReleaseInterpreter.Run

/-! Initially live explicit slots come only from array banks.
  Fixed arrays contain zero bytes. Variable arrays have zero length. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseDirectory (Bank Plan)

variable {domain : Nat → Prop} {m : RAM}
  {b : Bank} {banks : List Bank} {start size index storage row out lengths i machine : Nat}
  {bs : List UInt8}

def Cleared (domain : Nat → Prop) (m : RAM) (storage size : Nat) :=
  storage+size < 2^64 ∧ Mapped domain size storage ∧ ∀ k, storage ≤ k → k < storage+size → m k = 0

theorem Placement.initialValue (placed : Placement b size)
    (cleared : Cleared domain m storage size)
    (away : out+16 ≤ storage ∨ storage+size ≤ out)
    (apart : storage+size ≤ machine ∨ machine+352 ≤ storage)
    (valid : index < b.capacity) :
    Stored domain m machine out 0 index (slotPtr storage b index) b b.zeroValue := by
  obtain ⟨small, cleared⟩ := cleared
  obtain ⟨lo, hi⟩ := placed.slot (storage := storage) valid
  by_cases fixed : b.stride = b.width
  · rw [show b.zeroValue = List.replicate b.width 0 by
      simp [ReleaseDirectory.Bank.zeroValue, ReleaseDirectory.Bank.variable, fixed]]
    rw [fixed] at hi
    refine .fixed rfl fixed (List.length_replicate.symm) ⟨?_, ?_, ?_⟩ ?_ ?_
    · rw [List.length_replicate]; omega
    · rw [List.length_replicate]
      exact fun k a z => cleared.1 k (by omega) (by omega)
    · intro i x found
      obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp found
      rw [List.getElem_replicate] at value
      rw [List.length_replicate] at bound
      subst x
      rw [readLE, cleared.2 _ (by omega) (by omega)]
      rfl
    · rw [List.length_replicate]; omega
    rw [List.length_replicate]
    unfold MeterClear
    omega
  have stride := placed.stride.resolve_left fixed
  rw [stride] at hi
  rw [show b.zeroValue = [] by
    simp [ReleaseDirectory.Bank.zeroValue, ReleaseDirectory.Bank.variable, Ne.symm fixed]]
  refine .prefixed rfl fixed (fun k a z => cleared.1 k (by omega) (by omega)) ?_
    ⟨?_, ?_, ?_⟩ ?_ ?_
  · simp only [readLE, List.length_nil]
    rw [cleared.2 _ (by omega) (by omega), cleared.2 _ (by omega) (by omega)]
    rfl
  · simp only [List.length_nil]; omega
  · intro k a z; simp only [List.length_nil] at z; omega
  · intro i x found; simp at found
  · simp only [List.length_nil]; omega
  exact .inl rfl

theorem Placement.fresh (placed : Placement b size)
    (cleared : b.array = true → lengths = 0 ∧ Cleared domain m storage size ∧
      (out+16 ≤ storage ∨ storage+size ≤ out))
    (apart : storage+size ≤ machine ∨ machine+352 ≤ storage)
    (data : Row domain m row storage b 0 b.count) :
    Cells domain m machine out row storage lengths (ReleaseInterpreter.freshBank b) b 0 := by
  refine ⟨?_, ?_⟩
  · simpa only [ReleaseInterpreter.freshBank, ReleaseDirectory.Bank.initialValues,
      List.length_replicate] using data
  intro i xs found
  change b.initialValues[i]? = some xs at found
  obtain ⟨pos, value⟩ := List.getElem?_eq_some_iff.mp found
  unfold ReleaseDirectory.Bank.initialValues at pos value
  rw [List.getElem_replicate] at value
  rw [List.length_replicate] at pos
  subst xs
  have array : b.array = true := by
    unfold ReleaseDirectory.Bank.count at pos
    split at pos <;> simp_all
  obtain ⟨rfl, zero, away⟩ := cleared array
  have live := Nat.lt_of_lt_of_le pos placed.count
  exact placed.initialValue zero away apart (wrapped.small placed.capacity live)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
