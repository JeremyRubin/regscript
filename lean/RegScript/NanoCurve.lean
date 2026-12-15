import RegScript.NanoArithmetic
import RegScript.Schnorr

namespace RegScript.NanoBase
open VM.Schnorr

/-- Includes explicit composite moduli. Both the point formulas and the
extended-Euclidean inverse use the same limb operations. -/
def curveArithmetic : VM.Schnorr.Arithmetic where
  addNat := Arithmetic.add
  subNat := Arithmetic.sub
  mulNat := Arithmetic.mul
  divMod := Arithmetic.divMod
  addInt := ⟨Arithmetic.addInt⟩
  subInt := ⟨fun a b => Arithmetic.addInt a (-b)⟩
  mulInt := ⟨Arithmetic.mulInt⟩
  modInt := ⟨Arithmetic.modInt⟩
  powInt := ⟨Arithmetic.powInt⟩
  remainder_lt := fun a b h => by simp [Arithmetic.divMod_eq, Nat.mod_lt _ (Nat.pos_of_ne_zero h)]

theorem curveArithmetic_eq : curveArithmetic = nativeArithmetic := by
  unfold curveArithmetic nativeArithmetic
  congr 1
  · funext a b; exact Arithmetic.add_eq a b
  · funext a b; exact Arithmetic.sub_eq a b
  · funext a b; exact Arithmetic.mul_eq a b
  · funext a b; exact Arithmetic.divMod_eq a b
  · congr 1; funext a b; exact Arithmetic.addInt_eq a b
  · congr 1; funext a b; exact Arithmetic.addInt_eq a (-b)
  · congr 1; funext a b; exact Arithmetic.mulInt_eq a b
  · congr 1; funext a b; exact Arithmetic.modInt_eq a b
  · congr 1; funext a b; exact Arithmetic.powInt_eq a b

def schnorr := verifyWith curveArithmetic

theorem schnorr_eq : schnorr = VM.Schnorr.verify := by rw [schnorr, curveArithmetic_eq]

end RegScript.NanoBase
