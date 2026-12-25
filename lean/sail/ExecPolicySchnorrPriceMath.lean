import ExecPolicySchnorrPriceCode

/-! Widths up to 66 give at most nine eight-byte limbs and seventeen
  four-byte limbs. Every intermediate product therefore fits a register. -/
namespace RegScript.RV64.SailProof.PolicyOp.SchnorrPrice

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge
open VM (schnorrParams)

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel width : Nat} {work : Work} {d : VM.Domain}

def scaled (width : Nat) := (10*width+4) * (VM.units width)^2

def measured (width : Nat) := 199 + width * (50+4*((width+3)/4)^2)

theorem limits (bound : width ≤ 66) :
    scaled width ≤ 80000 ∧ measured width ≤ 80000 := by
  have wide : VM.units width ≤ 9 := by unfold VM.units; omega
  have narrow : (width+3)/4 ≤ 17 := by omega
  unfold scaled measured
  rw [Nat.pow_two, Nat.pow_two]
  have a := Nat.mul_le_mul (show 10*width+4 ≤ 664 by omega) (Nat.mul_le_mul wide wide)
  have b := Nat.mul_le_mul bound
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul narrow narrow)) 50)
  omega

theorem bounded (bound : (schnorrParams d).1 ≤ 66) : (schnorrParams d).2 ≤ 80000 := by
  cases d with
  | named id => simp only [schnorrParams]; split <;> decide
  | explicit w _ => exact Nat.max_le.mpr (limits (width := w) bound)

private theorem align (n : Nat) (bound : n < 2^64) :
    rv.mask n (2^64-4) = 4*(n/4) := by
  have low : (n &&& (2^64-4))%2^2 = 0 := by
    rw [Nat.and_mod_two_pow, show (2^64-4)%2^2 = 0 by omega, Nat.and_zero]
  have high : (n &&& (2^64-4))/2^2 = n/2^2 := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, show (2^64-4)/2^2 = 2^62-1 by omega,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  change (n &&& (2^64-4)) = _
  omega

private theorem registers (op : Alu) (w : Registers) :
    let fixed := op.mul (op.mask (op.plus (w 13) 3) (2^64-4)) (op.right (op.plus (w 13) 3) 2)
    let limbs := op.right (op.plus (w 13) 7) 3
    let weight := op.plus (op.plus (op.left (w 13) 3) (w 11)) 4
    computed op w 10 = op.mul (op.mul limbs limbs) weight ∧
      computed op w 11 = op.plus (op.mul (op.plus fixed 50) (w 13)) 199 ∧
      computed op w 13 = w 13 ∧ computed op w 15 = w 15 := ⟨rfl,rfl,rfl,rfl⟩

private theorem variableFee (n : Nat) (bound : n ≤ 66) :
    let limbs := rv.right (rv.plus n 7) 3
    let weight := rv.plus (rv.plus (rv.left n 3) (2*n)) 4
    rv.mul (rv.mul limbs limbs) weight = scaled n := by
  have add : rv.plus n 7 = n+7 := Nat.mod_eq_of_lt (by omega)
  have limbs : rv.right (rv.plus n 7) 3 = VM.units n := by
    rw [add]
    exact Nat.shiftRight_eq_div_pow _ _
  have weight : rv.plus (rv.plus (rv.left n 3) (2*n)) 4 = 10*n+4 := by
    change ((((n <<< 3)%2^64 + 2*n)%2^64)+4)%2^64 = _
    rw [Nat.shiftLeft_eq]
    omega
  have small : VM.units n ≤ 9 := by unfold VM.units; omega
  have sq : rv.mul (VM.units n) (VM.units n) = (VM.units n)^2 := by
    rw [Nat.pow_two]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul small small) (by decide))
  dsimp only
  rw [limbs,weight,sq]
  change ((VM.units n)^2 * (10*n+4))%2^64 = _
  rw [Nat.mul_comm]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (limits bound).1 (by decide))

private theorem measuredFee (n : Nat) (bound : n ≤ 66) :
    let fixed := rv.mul (rv.mask (rv.plus n 3) (2^64-4)) (rv.right (rv.plus n 3) 2)
    rv.plus (rv.mul (rv.plus fixed 50) n) 199 = measured n := by
  let q := (n+3)/4
  have small : q ≤ 17 := by unfold q; omega
  have fixed : rv.mul (4*q) q = 4*q^2 := by
    rw [Nat.pow_two, ← Nat.mul_assoc]
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 4 small) small) (by decide))
  have sq : 4*q^2 ≤ 1156 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul small small)
  have add : rv.plus (4*q^2) 50 = 50+4*q^2 := by simp only [rv, RV64.add]; omega
  have mul : rv.mul (50+4*q^2) n = n*(50+4*q^2) := by
    change ((50+4*q^2)*n)%2^64 = _
    rw [Nat.mul_comm]
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul bound (Nat.add_le_add_left sq 50)) (by decide))
  dsimp only
  rw [show rv.plus n 3 = n+3 from Nat.mod_eq_of_lt (by omega), align _ (by omega),
    show rv.right (n+3) 2 = q from Nat.shiftRight_eq_div_pow _ _, fixed, add, mul]
  change (n*(50+4*q^2)+199)%2^64 = _
  rw [Nat.add_comm]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (limits bound).2 (by decide))

theorem values (opWidth : w 13 = width) (twice : w 11 = 2*width) (bound : width ≤ 66) :
    let t := computed rv w
    t 10 = scaled width ∧ t 11 = measured width ∧ t 13 = w 13 ∧ t 15 = w 15 := by
  obtain ⟨x,y,rest⟩ := registers rv w
  rw [opWidth,twice] at x
  rw [opWidth] at y
  exact ⟨x.trans (variableFee width bound), y.trans (measuredFee width bound), rest⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.SchnorrPrice
