import RegScript.CSourceFrontend
import RegScript.Compute
import RegScript.Verifier.Programs.Walk

/-! Admission operates on backed witness spans and already authenticated
programs. The C driver checks lengths and parses the declaration before
accumulating an amount. Here each input denotes such a resolved operand. -/
namespace RegScript.Admission

open RegScript.Compute
open RestrictedC.Verifier
open RestrictedC.Verifier.Reservation

private def spanLimit : Nat := cEnumValue! "RS_MAX_WITNESS"
private def cLimit : Nat := cEnumValue! "RS_BLOCK_COMPUTE_LIMIT"
private def ticksPerCU : Nat := cEnumValue! "RS_TICKS_PER_CU"
private theorem constants : spanLimit = 4000000 ∧ cLimit = blockLimit ∧ ticksPerCU = 4 := by decide

/-- The production loop keeps the first sum above the limit, skipping later
additions so even a block of default-only inputs cannot overflow uint32. -/
def collect (limit : Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | n :: tail => collect limit (if acc ≤ limit then acc+n else acc) tail

theorem collect_exact_or_over (limit acc : Nat) (charges : List Nat) :
    min (limit+1) (collect limit acc charges) = min (limit+1) (acc+charges.sum) := by
  induction charges generalizing acc with
  | nil => simp [collect]
  | cons n tail ih =>
    simp only [collect, List.sum_cons, ih]
    split <;> omega

/-- After at most one cap-crossing addition, the C accumulator and tick
conversion still fit uint32. The already-validated contribution is at most
the default allowance on a maximum physical witness. -/
theorem collect_fits {acc : Nat} {charges : List Nat}
    (ha : acc ≤ 2*cLimit+164) (hc : ∀ c ∈ charges, c ≤ spanLimit+164) :
    collect cLimit acc charges ≤ 2*cLimit+164 := by
  induction charges generalizing acc with
  | nil => exact ha
  | cons n tail ih =>
    have hn := hc n (by simp)
    apply ih
    · split <;> simp [cLimit, spanLimit] at * <;> omega
    · exact fun c h => hc c (by simp [h])

/-- The same driver emits the complete declaration checked by Verifier.Source.Walk
and executes the arithmetic below. The pointer, span and header guards
precede the abstraction to a resolved Compute.Input. -/
theorem reserve_driver : Walk.rsReserveTransaction = driver.program := rfl

private structure Accumulator where
  total : Nat
  seen : Bool

private def accumulate (d : Driver) (acc : Accumulator) (input : Input) : Accumulator :=
  let (physical, declared, seen) := match input with
    | .other bytes => (bytes, none, acc.seen)
    | .register bytes amount => (bytes, amount, d.markSeen)
  let charge := declared.getD (d.defaultBase + physical)
  ⟨if acc.total ≤ cLimit then acc.total + charge else acc.total, seen⟩

private theorem loop_eq (inputs : List Input) (acc : Accumulator) :
    inputs.foldl (accumulate driver) acc =
      ⟨collect cLimit acc.total (inputs.map Input.contribution),
       acc.seen || inputs.any Input.participates⟩ := by
  induction inputs generalizing acc with
  | nil => simp [collect]
  | cons head tail ih =>
    rw [List.foldl_cons, ih]
    cases head <;> simp [accumulate, driver, Input.contribution, Input.participates, collect]

private def settle (seen : Bool) (total remaining ticks : Nat) :
    List Settlement → Option (Nat × Nat)
  | [] => some (remaining, ticks)
  | .resetIfAbsent amount :: tail => settle seen (if seen then total else amount) remaining ticks tail
  | .rejectOverdraft :: tail =>
    if total > remaining then none else settle seen total remaining ticks tail
  | .debit :: tail => settle seen total (remaining - total) ticks tail
  | .storeTicks :: tail => settle seen total remaining (ticksPerCU * total) tail

def reserve (remaining : Nat) (inputs : List Input) : Option (Nat × Nat) :=
  if remaining > cLimit then none else
  let acc := inputs.foldl (accumulate driver) ⟨driver.initialTotal, driver.initiallySeen⟩
  settle acc.seen acc.total remaining 0 driver.settlement

theorem reserve_eq (remaining : Nat) (inputs : List Input) :
    reserve remaining inputs =
      if remaining ≤ blockLimit ∧ reservation inputs ≤ remaining then
        some (remaining - reservation inputs, 4 * reservation inputs) else none := by
  have sums := collect_exact_or_over cLimit 0 (inputs.map Input.contribution)
  simp only [Nat.zero_add, constants.2.1] at sums
  rw [reserve, loop_eq]
  simp only [driver, settle, Bool.false_or, constants.2.1, constants.2.2, reservation]
  by_cases high : remaining > blockLimit
  · simp [high, Nat.not_le.mpr high]
  simp only [if_neg high, Nat.le_of_not_gt high, true_and]
  cases inputs.any Input.participates with
  | false => simp
  | true =>
    by_cases fits : (inputs.map Input.contribution).sum ≤ remaining
    · have same : collect blockLimit 0 (inputs.map Input.contribution) =
          (inputs.map Input.contribution).sum := by omega
      simp [fits, same, Nat.not_lt.mpr fits]
    · have over : remaining < collect blockLimit 0 (inputs.map Input.contribution) := by omega
      simp [fits, over]

end RegScript.Admission
