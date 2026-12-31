module
public import Lean.Data.RArray
import all Lean.Data.RArray

namespace RegScript.NanoBase.Symbolic.ReceiptBody

/-- Every index past the last entry follows the rightmost branch
to that same leaf. -/
public theorem get_last (f : Fin (n+1) → α) (k : Nat) (ge : n ≤ k) :
    (Lean.RArray.ofFn f (by omega)).get k = f ⟨n, by omega⟩ :=
  go 0 (n+1) (by omega) (by omega) rfl
where
  go lb ub h₁ h₂ (eq : ub = n+1) :
      (Lean.RArray.ofFn.go f lb ub h₁ h₂).get k = f ⟨n, by omega⟩ := by
    fun_induction Lean.RArray.ofFn.go
    case case1 =>
      simp only [Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]
      congr; omega
    case case2 ih₁ ih₂ =>
      rw [Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl, if_neg (by omega)]
      simpa only [Lean.RArray.get_eq_getImpl] using ih₂ eq

end RegScript.NanoBase.Symbolic.ReceiptBody
