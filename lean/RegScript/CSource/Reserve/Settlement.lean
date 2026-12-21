import RegScript.CSource.Reserve.Scan

namespace RegScript.CSource.Reserve

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def resetTotal (p : Plan) (args : Args) (a : Acc) : Option Nat := do
  let e : Env := ⟨args,some a,none,none⟩
  if ← test e p.reset then number e p.fallback else some a.total

/-- A successful result gives both stores in order, with no stores on
C rejection. Disjoint writable outputs are part of the caller contract. -/
def settle (p : Plan) (args : Args) (a : Acc) : Option (Option (Nat × Nat)) := do
  let initial : Env := ⟨args,some a,none,none⟩
  let total ← resetTotal p args a
  let e := {initial with acc := some {a with total}}
  if ← test e p.overdraft then return none
  let remaining ← args.block
  let debit ← number e p.debit
  let left := (remaining - debit.toUInt32).toNat
  guard args.ticks
  let ticks ← number {e with args := {args with block := some left.toUInt32}} p.ticks
  return some (left,ticks)

private theorem settle_eq (n : UInt32) (backed : Bool) (count : Nat) (a : Acc)
    (bound : n.toNat ≤ 4000000) :
    let charge := if a.participating then a.total else 0
    settle plan ⟨some n,true,backed,count⟩ a =
      some (if charge ≤ n.toNat then some (n.toNat - charge,4*charge) else none) := by
  intro charge
  let args : Args := ⟨some n,true,backed,count⟩
  have reset : resetTotal plan args a = some charge := by
    obtain ⟨total,_|_⟩ := a <;> rfl
  let e : Env := ⟨args,some {a with total := charge},none,none⟩
  have high : test e plan.overdraft = some (decide (charge > n.toNat)) := by rfl
  have amount : number e plan.debit = some charge := by rfl
  have result (left : UInt32) :
      number {e with args := {args with block := some left}} plan.ticks =
        some ((4 * charge) % 2^32) := by rfl
  rw [settle]
  dsimp only [e, args] at reset high amount result
  simp only [reset, bind, Option.bind_some, high, amount, result, guard, if_true, pure,
    decide_eq_true_eq]
  by_cases ok : charge ≤ n.toNat
  · have fits : charge < 2^32 := by have := n.toNat_lt; omega
    have cast : charge.toUInt32.toNat = charge := UInt32.toNat_ofNat_of_lt' fits
    have enough : charge.toUInt32 ≤ n := by simpa [UInt32.le_iff_toNat_le, cast] using ok
    simp only [if_pos ok, if_neg (Nat.not_lt_of_ge ok), UInt32.toNat_sub_of_le _ _ enough, cast,
      Nat.mod_eq_of_lt (show 4 * charge < 2^32 by omega)]
  simp [ok, Nat.lt_of_not_ge ok]

theorem settlement (n : UInt32) (backed : Bool) (count : Nat) (xs : List Compute.Input)
    (bound : n.toNat ≤ Compute.blockLimit) :
    settle plan ⟨some n,true,backed,count⟩ (summary ⟨0,false⟩ xs) =
      some (Admission.reserve n.toNat xs) := by
  rw [settle_eq _ _ _ _ bound, Admission.reserve_eq]
  have sums := Admission.collect_exact_or_over 4000000 0 (xs.map Compute.Input.contribution)
  simp only [summary, Compute.reservation, Bool.false_or, bound, true_and]
  change n.toNat ≤ 4000000 at bound
  cases xs.any Compute.Input.participates
  · rfl
  simp only [if_true]
  by_cases fits : (xs.map Compute.Input.contribution).sum ≤ n.toNat
  · have same : Admission.collect 4000000 0 (xs.map Compute.Input.contribution) =
        (xs.map Compute.Input.contribution).sum := by omega
    simp [same, fits]
  have high : ¬Admission.collect 4000000 0 (xs.map Compute.Input.contribution) ≤ n.toNat := by omega
  simp [fits, high]

end RegScript.CSource.Reserve
