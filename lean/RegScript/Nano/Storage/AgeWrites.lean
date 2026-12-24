import RegScript.Nano.Storage.StoreWriteLayout

namespace RegScript.NanoBase.OperandFrame.StoreFrame

theorem age_unrelated (id : Fin bs) (cs : Nat) (j : Fin 8160) :
    unrelated (store bs cs) id ((ageFile bs cs).pin j) :=
  ⟨fun i => before_symm _ _ (age_register bs cs i) j,
    before_symm _ _ (age_count id cs) j,
    fun i => before_symm _ _ (age_slot id i) j⟩

theorem age_argument (bs cs : Nat) (slot : Fin 5) :
    before (ageFile bs cs) (instructionLayout bs cs (slot.castLE (by decide))) := by
  apply before_symm
  intro i
  rw [←argumentPin bs cs slot i]
  exact age_arguments bs cs _

end RegScript.NanoBase.OperandFrame.StoreFrame
