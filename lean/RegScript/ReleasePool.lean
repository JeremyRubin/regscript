import RegScript.ReleaseTransport
import RegScript.Admission
import RegScript.PooledEntry

/-! Transaction-level admission and execution of the declared-bank leaf.

The host supplies the spent outputs and physical witnesses in input order,
classifies every spend, validates other leaf types and enforces block weight.
A false classification as an unrelated input would bypass RegScript checks.
The host also selects the verifier for the same decoder as admission. -/
namespace RegScript.ReleasePool

open PooledEntry (Receipt Observation)

abbrev Witness := List Bytes

/-- An absent witness field is distinct from a serialized empty stack.
A transaction with a RegScript spend serializes every sibling's stack. -/
inductive Input where
  | other (witness : Option Witness)
  | register (witness : Witness)

def Input.serialized : Input → Bool
  | .other witness => witness.isSome
  | .register _ => true

abbrev Verify := Host.Tx → UInt32 → Witness → UInt32 → Observation

def Accounts (verify : Verify) : Prop :=
  ∀ tx index witness ticks next receipt,
    verify tx index witness ticks = ⟨true, next, receipt⟩ →
    next = receipt.remaining ∧ next.toNat + receipt.spent.toNat = ticks.toNat

/-- Only the authenticated header can replace a default contribution.
The default always uses the size of the physical witness, including annex. -/
def contribution (decode : ZstdTransport.Decoder) : Host.Input × Input → Option Compute.Input
  | (_, .other witness) => do
    let physical := (witness.map Host.witnessSize).getD 0
    guard (physical ≤ Compute.blockLimit)
    return .other physical
  | (input, .register witness) => do
    let spend ← ReleaseTransport.authenticate decode input.spent witness
    let physical := Host.witnessSize witness
    guard (spend.envelope.program.length ≤ Compute.blockLimit ∧
      spend.envelope.program.length ≤ 16 * physical)
    return .register physical spend.envelope.declared

def resolve (decode : ZstdTransport.Decoder) (tx : Host.Tx) (inputs : List Input) :
    Option (List Compute.Input) := do
  guard (inputs.length = tx.inputs.length ∧ inputs.length ≤ 2^32)
  guard (inputs.all Input.serialized || !inputs.any Input.serialized)
  (tx.inputs.zip inputs).mapM (contribution decode)

/-- The second pass uses the original transaction, witness and input index.
Only the tick balance passes from one participating spend to the next. -/
def run (verify : Verify) (tx : Host.Tx) : Nat → List Input → UInt32 →
    Option (List Receipt × UInt32)
  | _, [], ticks => some ([], ticks)
  | i, .other _ :: tail, ticks => run verify tx (i+1) tail ticks
  | i, .register witness :: tail, ticks => do
    let ⟨true, next, r⟩ := verify tx i.toUInt32 witness ticks | none
    let (rs, final) ← run verify tx (i+1) tail next
    return (r :: rs, final)

structure Result where
  blockRemaining : Nat
  ticks : UInt32
  receipts : List Receipt
  deriving Repr, DecidableEq

def verifyTransaction (decode : ZstdTransport.Decoder) (verify : Verify)
    (tx : Host.Tx) (inputs : List Input) (block : Nat) : Option Result := do
  let charges ← resolve decode tx inputs
  let (left, ticks) ← Admission.reserve block charges
  let (receipts, final) ← run verify tx 0 inputs ticks.toUInt32
  return ⟨left, final, receipts⟩

/-- Successful receipts form a chain in transaction order, skipping exactly
the unrelated inputs. No index wraps and each call must have succeeded. -/
inductive Ordered (verify : Verify) (tx : Host.Tx) :
    Nat → List Input → UInt32 → List Receipt → UInt32 → Prop
  | nil (i ticks) : Ordered verify tx i [] ticks [] ticks
  | other {i w tail ticks rs final} :
      Ordered verify tx (i+1) tail ticks rs final →
      Ordered verify tx i (.other w :: tail) ticks rs final
  | register {i w tail ticks r rs final} :
      i.toUInt32.toNat = i →
      verify tx i.toUInt32 w ticks = ⟨true, r.remaining, r⟩ →
      Ordered verify tx (i+1) tail r.remaining rs final →
      Ordered verify tx i (.register w :: tail) ticks (r :: rs) final

theorem Ordered.run_eq {verify tx i inputs ticks rs final}
    (ordered : Ordered verify tx i inputs ticks rs final) :
    run verify tx i inputs ticks = some (rs, final) := by
  induction ordered with
  | nil => rfl
  | other _ ih => exact ih
  | register _ accepted _ ih => simp [run, accepted, ih]

theorem run_ordered {verify tx i inputs ticks rs final} (accounts : Accounts verify)
    (fits : i + inputs.length ≤ 2^32)
    (ok : run verify tx i inputs ticks = some (rs, final)) :
    Ordered verify tx i inputs ticks rs final := by
  induction inputs generalizing i ticks rs with
  | nil => cases ok; exact .nil _ _
  | cons head tail ih =>
    simp only [List.length_cons] at fits
    cases head with
    | other => exact .other (ih (by omega) ok)
    | register witness =>
      rw [run] at ok
      cases result : verify tx i.toUInt32 witness ticks with
      | mk accept next r =>
        rw [result] at ok
        cases accept
        · contradiction
        simp only [bind, Option.bind_eq_some_iff] at ok
        obtain ⟨⟨rest,t⟩, tailOk, last⟩ := ok
        cases last
        have left := (accounts _ _ _ _ _ _ result).1
        subst next
        exact .register (UInt32.toNat_ofNat_of_lt' (by change i < 2^32; omega))
          result (ih (by omega) tailOk)

def debits (rs : List Receipt) := rs.map (fun r => r.spent.toNat)

theorem Ordered.conservation {verify tx i inputs ticks rs final} (accounts : Accounts verify)
    (ordered : Ordered verify tx i inputs ticks rs final) :
    final.toNat + (debits rs).sum = ticks.toNat := by
  induction ordered with
  | nil => simp [debits]
  | other _ ih => exact ih
  | register _ accepted _ ih =>
    have := (accounts _ _ _ _ _ _ accepted).2
    simp only [debits, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem resolve_exact {decode tx inputs charges}
    (ok : resolve decode tx inputs = some charges) :
    inputs.length = tx.inputs.length ∧ inputs.length ≤ 2^32 ∧
    (inputs.all Input.serialized ∨ inputs.any Input.serialized = false) ∧
    (tx.inputs.zip inputs).mapM (contribution decode) = some charges := by
  unfold resolve guard at ok
  split at ok
  · rename_i len
    split at ok
    · rename_i serialized
      exact ⟨len.1, len.2, by simpa only [Bool.or_eq_true, Bool.not_eq_true'] using serialized, ok⟩
    · contradiction
  · contradiction


private theorem resolved_at {decode : ZstdTransport.Decoder} {prevouts : List Host.Input}
    {inputs : List Input} {charges : List Compute.Input}
    (same : inputs.length = prevouts.length)
    (ok : (prevouts.zip inputs).mapM (contribution decode) = some charges) :
    charges.length = inputs.length ∧ ∀ (i : Nat) x y, prevouts[i]? = some x → inputs[i]? = some y →
      ∃ c, charges[i]? = some c ∧ contribution decode (x, y) = some c := by
  induction prevouts generalizing inputs charges with
  | nil =>
    cases inputs with
    | nil => cases ok; simp
    | cons => simp at same
  | cons x xs ih =>
    cases inputs with
    | nil => simp at same
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at same
      simp only [List.zip_cons_cons, List.mapM_cons, bind, Option.bind_eq_some_iff] at ok
      obtain ⟨c, head, cs, tail, last⟩ := ok
      cases last
      obtain ⟨len, entry⟩ := ih same tail
      refine ⟨by simp [len], ?_⟩
      intro i a b ha hb
      cases i with
      | zero => cases ha; cases hb; exact ⟨c, rfl, head⟩
      | succ i => exact entry i a b ha hb

/-- Match each reservation operand to the spent output and actual witness
at that index. Equal lengths rule out truncation by zip. -/
theorem resolve_at {decode tx inputs charges}
    (ok : resolve decode tx inputs = some charges) :
    charges.length = tx.inputs.length ∧
    ∀ (i : Nat) x y, tx.inputs[i]? = some x → inputs[i]? = some y →
      ∃ c, charges[i]? = some c ∧ contribution decode (x, y) = some c := by
  obtain ⟨len, _, _, mapped⟩ := resolve_exact ok
  obtain ⟨size, entry⟩ := resolved_at len mapped
  exact ⟨size.trans len, entry⟩

theorem register_at {decode tx inputs charges} {i : Nat} {x w}
    (ok : resolve decode tx inputs = some charges)
    (spent : tx.inputs[i]? = some x) (witness : inputs[i]? = some (.register w)) :
    ∃ spend, ReleaseTransport.authenticate decode x.spent w = some spend ∧
      charges[i]? = some (.register (Host.witnessSize w) spend.envelope.declared) := by
  obtain ⟨c, found, valid⟩ := (resolve_at ok).2 i _ _ spent witness
  simp [contribution, guard, Option.bind_eq_some_iff] at valid
  obtain ⟨spend, authenticated, _, rfl⟩ := valid
  exact ⟨spend, authenticated, found⟩

/-- Each successful transaction has exactly one reservation and an ordered
execution starting with all its ticks. The converse rules out extra failure
modes between authentication, reservation and the verifier calls. -/
theorem verifyTransaction_iff {decode verify tx inputs block result} (accounts : Accounts verify) :
    verifyTransaction decode verify tx inputs block = some result ↔
    ∃ charges, resolve decode tx inputs = some charges ∧ block ≤ Compute.blockLimit ∧
      result.blockRemaining + Compute.reservation charges = block ∧
      Ordered verify tx 0 inputs (4 * Compute.reservation charges).toUInt32
        result.receipts result.ticks := by
  constructor
  · intro ok
    simp only [verifyTransaction, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨charges, resolved, ⟨left, ticks⟩, reserved, ⟨rs, final⟩, ran, eq⟩ := ok
    cases eq
    rw [Admission.reserve_eq] at reserved
    split at reserved
    · rename_i bounds
      cases reserved
      exact ⟨charges, resolved, bounds.1, Nat.sub_add_cancel bounds.2,
        run_ordered accounts (by simpa using (resolve_exact resolved).2.1) ran⟩
    · contradiction
  · rintro ⟨charges, resolved, bounded, exactBlock, ordered⟩
    have enough : Compute.reservation charges ≤ block := by omega
    have left : block - Compute.reservation charges = result.blockRemaining := by omega
    simp only [verifyTransaction, resolved, Admission.reserve_eq,
      if_pos (And.intro bounded enough), left, bind, Option.bind_some, ordered.run_eq]
    rfl

/-- Debit the full CU reservation even when the last input leaves unused
ticks. Receipt debits in the same order give exactly the final balance. -/
theorem conservation {decode verify tx inputs block result} (accounts : Accounts verify)
    (ok : verifyTransaction decode verify tx inputs block = some result) :
    ∃ charges, resolve decode tx inputs = some charges ∧ block ≤ Compute.blockLimit ∧
      result.blockRemaining + Compute.reservation charges = block ∧
      result.ticks.toNat + (debits result.receipts).sum = 4 * Compute.reservation charges ∧
      Compute.debitAll (4 * Compute.reservation charges) (debits result.receipts) =
        some result.ticks.toNat := by
  obtain ⟨charges, resolved, bounded, blockEq, ordered⟩ :=
    (verifyTransaction_iff accounts).mp ok
  have fits : 4 * Compute.reservation charges < UInt32.size := by
    change 4 * Compute.reservation charges < 2^32
    unfold Compute.blockLimit at bounded
    omega
  have exactTicks := ordered.conservation accounts
  rw [Nat.toUInt32, UInt32.toNat_ofNat_of_lt' fits] at exactTicks
  refine ⟨charges, resolved, bounded, blockEq, exactTicks, ?_⟩
  rw [Compute.debitAll_exact, if_pos (by omega), show
    4 * Compute.reservation charges - (debits result.receipts).sum = result.ticks.toNat by omega]

end RegScript.ReleasePool
