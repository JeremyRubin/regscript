import RegScript.CSourceFrontend
import RegScript.Compute

/-! Admission operates on backed witness spans and already authenticated
programs. The C driver checks lengths and parses the declaration before
accumulating an amount. Here each input denotes such a resolved operand. -/
namespace RegScript.Admission

open RegScript.Compute
open Lean Elab Term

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

/-- Translate the checked accumulator and final balance updates of
rs_reserve_transaction. Pointer validity and header decoding are separate.
A change to the imported C driver invalidates this translation. -/
private def reserveBody := r#"_Bool rs_reserve_transaction(uint32_t *block_remaining_cu, const RsComputeInput *inputs, size_t count, uint32_t *transaction_ticks) {
    if (!block_remaining_cu || !transaction_ticks || (!inputs && count) || *block_remaining_cu > RS_BLOCK_COMPUTE_LIMIT)
        return 0;
    uint32_t total = 0;
    _Bool participating = 0;
    for (size_t i = 0; i < count; ++i) {
        size_t physical = inputs[i].physical_witness_bytes;
        if (physical > RS_MAX_WITNESS)
            return 0;
        uint32_t contribution = 4294967295U;
        if (inputs[i].program) {
            participating = 1;
            RsSpan program = *inputs[i].program;
            if (!program.data || program.len > RS_MAX_WITNESS || program.len > 16 * physical)
                return 0;
            Reader r = {program, 0};
            unsigned int banks;
            if (!read_deque_header(&r, &banks, &contribution))
                return 0;
        }
        if (total <= RS_BLOCK_COMPUTE_LIMIT)
            total += contribution == 4294967295U ? 164U + (uint32_t)physical : contribution;
    }
    if (!participating)
        total = 0;
    if (total > *block_remaining_cu)
        return 0;
    *block_remaining_cu -= total;
    *transaction_ticks = RS_TICKS_PER_CU * total;
    return 1;
}"#

private def normalize (s : String) :=
  (s.replace "(4294967295U)" "4294967295U").replace "(4294967295)" "4294967295U"

elab "cReserve!" : term => do
  let source ← RegScript.CSource.clangDefinition "rs_reserve_transaction" (← getFileName)
  unless normalize source == reserveBody do throwError "unsupported transaction reservation driver: {source}"
  elabTerm (← `(fun (remaining : Nat) (inputs : List Input) =>
    let total := if inputs.any Input.participates then
      collect cLimit 0 (inputs.map Input.contribution) else 0
    if remaining ≤ cLimit ∧ total ≤ remaining then some (remaining-total, ticksPerCU*total)
    else none)) none

theorem reserve_eq (remaining : Nat) (inputs : List Input) :
    cReserve! remaining inputs =
      if remaining ≤ blockLimit ∧ reservation inputs ≤ remaining then
        some (remaining - reservation inputs, 4 * reservation inputs) else none := by
  dsimp
  have sums := collect_exact_or_over cLimit 0 (inputs.map Input.contribution)
  simp only [Nat.zero_add, constants.2.1] at sums
  unfold reservation
  cases seen : inputs.any Input.participates
  · simp [constants.2.1]
  · simp only [if_true, constants.2.1, constants.2.2] at *
    by_cases ok : remaining ≤ blockLimit ∧ (inputs.map Input.contribution).sum ≤ remaining
    · have same : collect blockLimit 0 (inputs.map Input.contribution) =
          (inputs.map Input.contribution).sum := by omega
      simp [ok, same]
    · have over : ¬ (remaining ≤ blockLimit ∧ collect blockLimit 0 (inputs.map Input.contribution) ≤ remaining) := by omega
      simp [ok, over]

end RegScript.Admission
