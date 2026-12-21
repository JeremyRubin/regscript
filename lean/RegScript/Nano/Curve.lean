import RegScript.Nano.Curve.Inverse
import RegScript.Nano.Curve.Domain
import RegScript.Nano.Curve.Residue
import RegScript.Nano.Curve.Multiply
import RegScript.Schnorr
import RegScript.Policy

namespace RegScript.NanoBase
open VM.Schnorr

/-- Includes explicit composite moduli. Both the point formulas and the
extended-Euclidean inverse use the same limb operations. -/
def curveArithmetic : VM.Schnorr.Arithmetic where
  addNat := Arithmetic.add
  subNat := Arithmetic.sub
  mulNat := Multiply.mul
  modNat := Arithmetic.residue
  divMod := Arithmetic.divMod
  addInt := ⟨Arithmetic.addInt⟩
  subInt := ⟨fun a b => Arithmetic.addInt a (-b)⟩
  mulInt := ⟨Multiply.mulInt⟩
  modInt := ⟨Arithmetic.residueInt⟩
  powInt := ⟨Multiply.powInt⟩
  remainder_lt := fun a b h => by simp [Arithmetic.divMod_eq, Nat.mod_lt _ (Nat.pos_of_ne_zero h)]

theorem curveArithmetic_eq : curveArithmetic = nativeArithmetic := by
  unfold curveArithmetic nativeArithmetic
  congr 1
  · funext a b; exact Arithmetic.add_eq a b
  · funext a b; exact Arithmetic.sub_eq a b
  · funext a b; exact Multiply.mul_eq a b
  · funext a b; exact Arithmetic.residue_eq a b
  · funext a b; exact Arithmetic.divMod_eq a b
  · congr 1; funext a b; exact Arithmetic.addInt_eq a b
  · congr 1; funext a b; exact Arithmetic.addInt_eq a (-b)
  · congr 1; funext a b; exact Multiply.mulInt_eq a b
  · congr 1; funext a b; exact Arithmetic.residueInt_eq a b
  · congr 1; funext a b; exact Multiply.powInt_eq a b

private def root := CurveRoot.root

private def packedRoot := rootWith curveArithmetic

@[csimp] private theorem root_packed : root = packedRoot := by
  rw [root, packedRoot, CurveRoot.root_eq, curveArithmetic_eq]

private def inverse := Inverse.inverse
private def packedInverse := invertWith curveArithmetic

@[csimp] private theorem inverse_packed : inverse = packedInverse := by
  rw [inverse, packedInverse, Inverse.inverse_eq, curveArithmetic_eq]

def schnorr := verifyUsing curveArithmetic root inverse (multiplyAddWith curveArithmetic)

theorem schnorr_eq : schnorr = VM.Schnorr.verify := by
  rw [schnorr, root, CurveRoot.root_eq, inverse, Inverse.inverse_eq, curveArithmetic_eq]
  rfl

private def packedDomain (width : Nat) (fields : Bytes) : Bool :=
  let get := fun i => VM.unsigned ((fields.drop (i*width)).take width)
  let p := get 0
  let a := get 1
  let b := get 2
  let x := get 3
  let y := get 4
  let n := get 5
  fields.head? != some 0 && !(Arithmetic.lt p 5) && p % 2 == 1 && !(Arithmetic.lt n 2) &&
    Arithmetic.lt a p && Arithmetic.lt b p && Arithmetic.lt x p && Arithmetic.lt y p &&
    (Arithmetic.divMod (Arithmetic.mul y y) p).2 ==
      (Arithmetic.divMod (Arithmetic.add (Arithmetic.add (Arithmetic.mul (Arithmetic.mul x x) x)
        (Arithmetic.mul a x)) b) p).2

private theorem packedDomain_eq : packedDomain = VM.validDomain := by
  funext w fields
  have ge (a b : Nat) : (!decide (a < b)) = decide (b ≤ a) := by
    by_cases h : a < b <;> simp [h, show (b ≤ a) ↔ ¬a < b by omega]
  simp [packedDomain, ge, VM.validDomain, Arithmetic.divMod_eq, Nat.pow_succ]

def curveDomain := DomainCircuit.valid

theorem curveDomain_eq : curveDomain = VM.validDomain := DomainCircuit.valid_eq

@[csimp] private theorem curveDomain_packed : curveDomain = packedDomain :=
  curveDomain_eq.trans packedDomain_eq.symm

end RegScript.NanoBase
