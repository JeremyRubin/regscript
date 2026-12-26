import InputReserveLoad
import InputReserveChargeCode

/-! After the kind and counts are checked, a default declaration uses
  the physical allowance. An explicit amount replaces it, including zero. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {a : RAM} {w r : Registers}
  {fuel f total cost base : Nat} {v : Option Nat}

structure Pending (r w : Registers) (f base cost : Nat) : Prop extends Active r w f where
  budget : w 9 = base+76
  ticks : w 8 = base+100
  flag : w 10 = 1
  acc : w 20 = cost
  bound : cost ≤ 4000164

private theorem sum (small : cost ≤ 4000164) :
    rv.addWord (rv.mask (rv.subWord 0 (rv.ltU 0 4000001)) cost) 0 = cost := by
  have eq : rv.mask (rv.subWord 0 (rv.ltU 0 4000001)) cost = cost := by
    change (2^64-1) &&& cost = cost
    rw [Nat.and_comm]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  rw [eq]
  change sx 32 ((cost+0)%2^32) = cost
  rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  exact if_pos (by omega)

private theorem oneLeft (one : One r w f base) : accumulated rv w 18 = 0 := by
  have left (op : Alu) : accumulated op w 18 = op.plus (w 18) (2^64-1) := rfl
  rw [left, one.count]
  change (1+(2^64-1)) % 2^64 = 0
  omega

private theorem pending (one : One r w f base) (flag : w 10 = 1)
    (charge : w 11 = cost) (small : cost ≤ 4000164) :
    Pending r (accumulated rv w) f base cost := by
  have fixed (op : Alu) : Active r (accumulated op w) f := by
    unfold accumulated
    iterate 6 refine Active.set ?_ (by decide)
    exact one.toActive
  refine ⟨fixed rv, one.budget, one.ticks, flag, ?_, small⟩
  change rv.addWord (rv.mask (rv.subWord 0 (rv.ltU (w 20) (w 26))) (w 11)) (w 20) = cost
  rw [one.acc, one.cutoff, charge]
  exact sum small

theorem One.advance (one : One r w f base)
    (hit : Link.AtPC text domain s fuel (48+89) w a)
    (charge : w 11 = cost) (small : cost ≤ 4000164) :
    ∃ k t, Link.AtPC text domain s k (48+125) t a ∧ Pending r t f base cost := by
  let t := put w 10 (rv.plus 0 1)
  have c : ChargeCode (loadLinked text 0) := charge_code
  have flag : One r t f base := one.keep (Held.refl.set (d := 10) (by decide))
  have step : Link.AtPC text domain s (fuel+2) (48+54) t a :=
    hit.then_tail verifier_image (by decide) (c.flag rv w)
  have add := c.add rv t
  dsimp only at add
  rw [if_pos (oneLeft flag)] at add
  exact ⟨_, _, step.then_tail verifier_image (by decide) add, pending flag rfl charge small⟩

theorem One.amount (one : One r w f base)
    (hit : Link.AtPC text domain s fuel (selected (some v)) w a)
    (size : w 19 = total) (small : total ≤ 4000000) (declared : w 11 = value v)
    (valid : ∀ n, v = some n → n ≤ 4000000) :
    ∃ k t, Link.AtPC text domain s k (48+125) t a ∧
      Pending r t f base (v.getD (164+total)) := by
  cases v with
  | none =>
    change Link.AtPC text domain s fuel (48+88) w a at hit
    have c : ChargeCode (loadLinked text 0) := charge_code
    have step := hit.then_tail verifier_image (by decide) (c.defaultCost rv w)
    have live := one.keep (Held.refl.set (d := 11) (v := rv.plus (w 19) 164) (by decide))
    refine live.advance step ?_ (by simp; omega)
    change rv.plus (w 19) 164 = 164+total
    rw [size]
    exact (Nat.mod_eq_of_lt (by omega : total+164 < 2^64)).trans (Nat.add_comm _ _)
  | some n =>
    exact one.advance (cost := n) hit declared (by have := valid n rfl; omega)

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
