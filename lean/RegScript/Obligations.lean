import RegScript.Proof

namespace RegScript.Proof
open VM

theorem observe_guarded [Decidable p] (v : Option α) (P : α → Prop) :
    observe False P (if p then v else none) ↔ p ∧ observe False P v := by
  by_cases h : p <;> simp [h, observe]

theorem observe_debit (st : Machine) (n : Nat) (P : Machine → Prop) :
    observe False P (st.debit n) ↔ n ≤ st.work ∧ P { st with work := st.work - n } := by
  by_cases h : n ≤ st.work <;> simp [Machine.debit, h, observe]

theorem observe_guard [Decidable p] (P : Unit → Prop) :
    observe False P (guard p : Option Unit) ↔ p ∧ P () := by
  by_cases h : p <;> simp [guard, h, observe, pure, failure, Alternative.failure]

end RegScript.Proof
