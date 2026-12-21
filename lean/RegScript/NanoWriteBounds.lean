import RegScript.Nano.Storage.StoreFrame
import RegScript.Nano.Operand.Store

namespace RegScript.NanoBase.OperandFrame.StoreFrame
open ReleaseMachine

theorem after_write_fits (bs cs dst : Nat) (st next : State) (v : Bytes)
    (old : fits bs cs st) (wrote : ReleaseMachine.write dst v st=some ((),next)) : fits bs cs next := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const] at old ⊢
  by_cases push : dst=15
  · subst dst
    cases banks : st.banks with
    | nil =>
      have miss : ReleaseMachine.bank 0 st=none := by simp [ReleaseMachine.bank,banks]
      simp [ReleaseMachine.write,ReleaseMachine.push,bind,StateT.bind,miss] at wrote
    | cons b rest =>
      rw [nativePush st v b rest banks] at wrote
      split at wrote <;> try contradiction
      rename_i accepted
      simp only [Bool.and_eq_true,decide_eq_true_eq] at accepted
      have oldBank := old.2 b (by simp [banks])
      simp only [validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at oldBank
      have bounded : v.length≤b.shape.width := by
        simp only [BankStorage.Shape.accepts,Bool.and_eq_true,decide_eq_true_eq] at accepted
        exact accepted.1.1
      cases wrote
      refine ⟨⟨by simpa [banks] using old.1.1,old.1.2⟩,?_⟩
      intro a member
      rcases List.mem_cons.mp member with head|rest_
      · subst a
        simp only [validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.length_append,List.length_singleton]
        refine ⟨⟨by omega,oldBank.1.2⟩,?_⟩
        intro value hv
        rcases List.mem_append.mp hv with prev|last
        · exact oldBank.2 value prev
        · simpa using (List.mem_singleton.mp last) ▸ (Nat.le_trans bounded oldBank.1.2.2.2.2)
      · exact old.2 a (by simp [banks,rest_])
  · rw [nativeReg _ _ _ push] at wrote
    split at wrote <;> try contradiction
    rename_i bounds
    cases wrote
    refine ⟨⟨old.1.1,?_⟩,old.2⟩
    intro i;change (if i.val=dst then v else st.registers i).length≤520;split
    · exact bounds.2
    · exact old.1.2 i

end RegScript.NanoBase.OperandFrame.StoreFrame
