import RegScript.ReleaseTransport
import RegScript.Admission
import RegScript.PooledEntry

/-! Transaction-level admission and execution of the declared-bank leaf.

The host supplies the spent outputs and physical witnesses in input order,
classifies every spend, validates other leaf types and debits all physical
weight outside the RegScript inputs before passing the remaining WU.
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

/-- The host has already charged the rest of the transaction. Each
RegScript input costs its physical weight plus its own excess. -/
def admit (block : Nat) (charges : List Compute.Input) : Option (Nat × List Nat) :=
  if block ≤ Compute.blockLimit ∧ Compute.inputWeight charges ≤ block then
    some (block - Compute.inputWeight charges, Compute.allowances charges)
  else none

/-- Consume exactly one allowance per participating input. A receipt's
remaining ticks are local to that input, even if the next one fails. -/
def run (verify : Verify) (tx : Host.Tx) : Nat → List Input → List Nat →
    Option (List Receipt)
  | _, [], [] => some []
  | i, .other _ :: tail, units => run verify tx (i+1) tail units
  | i, .register witness :: tail, cu :: units => do
    let ⟨true, _, r⟩ := verify tx i.toUInt32 witness (4 * cu).toUInt32 | none
    return r :: (← run verify tx (i+1) tail units)
  | _, _, _ => none

structure Result where
  blockRemaining : Nat
  receipts : List Receipt
  deriving Repr, DecidableEq

def verifyTransaction (decode : ZstdTransport.Decoder) (verify : Verify)
    (tx : Host.Tx) (inputs : List Input) (block : Nat) : Option Result := do
  let charges ← resolve decode tx inputs
  let (left, units) ← admit block charges
  return ⟨left, ← run verify tx 0 inputs units⟩

inductive Ordered (verify : Verify) (tx : Host.Tx) :
    Nat → List Input → List Nat → List Receipt → Prop
  | nil (i) : Ordered verify tx i [] [] []
  | other {i w tail units rs} :
      Ordered verify tx (i+1) tail units rs →
      Ordered verify tx i (.other w :: tail) units rs
  | register {i w tail cu units r rs} :
      i.toUInt32.toNat = i →
      verify tx i.toUInt32 w (4 * cu).toUInt32 = ⟨true, r.remaining, r⟩ →
      Ordered verify tx (i+1) tail units rs →
      Ordered verify tx i (.register w :: tail) (cu :: units) (r :: rs)

theorem Ordered.run_eq {verify tx i inputs units rs}
    (ordered : Ordered verify tx i inputs units rs) :
    run verify tx i inputs units = some rs := by
  induction ordered with
  | nil => rfl
  | other _ ih => exact ih
  | register _ accepted _ ih => rw [run, accepted]; simp only [ih]; rfl

theorem run_ordered {verify tx i inputs units rs} (accounts : Accounts verify)
    (fits : i + inputs.length ≤ 2^32)
    (ok : run verify tx i inputs units = some rs) :
    Ordered verify tx i inputs units rs := by
  induction inputs generalizing i units rs with
  | nil => cases units <;> cases ok; exact .nil _
  | cons head tail ih =>
    simp only [List.length_cons] at fits
    cases head with
    | other => exact .other (ih (by omega) ok)
    | register witness =>
      cases units with
      | nil => contradiction
      | cons cu rest =>
        rw [run] at ok
        cases result : verify tx i.toUInt32 witness (4 * cu).toUInt32 with
        | mk accept next r =>
          rw [result] at ok
          cases accept
          · contradiction
          simp only [bind, Option.bind_eq_some_iff] at ok
          obtain ⟨tailRs, tailOk, last⟩ := ok
          cases last
          have left := (accounts _ _ _ _ _ _ result).1
          subst next
          exact .register (UInt32.toNat_ofNat_of_lt' (by change i < 2^32; omega))
            result (ih (by omega) tailOk)

def debits (rs : List Receipt) := rs.map (fun r => r.spent.toNat)

theorem Ordered.conservation {verify tx i inputs units rs} (accounts : Accounts verify)
    (ordered : Ordered verify tx i inputs units rs) (fits : units.sum ≤ Compute.blockLimit) :
    Compute.Paid (debits rs) units ∧
    rs.map (fun r => r.remaining.toNat + r.spent.toNat) = units.map (4 * ·) := by
  induction ordered with
  | nil => exact ⟨.nil, rfl⟩
  | other _ ih => exact ih fits
  | @register i w tail cu units r rs _ accepted _ ih =>
    simp only [List.sum_cons, Compute.blockLimit] at fits
    have exactTicks := (accounts _ _ _ _ _ _ accepted).2
    have bound : 4 * cu < UInt32.size := by change 4 * cu < 2^32; omega
    rw [Nat.toUInt32, UInt32.toNat_ofNat_of_lt' bound] at exactTicks
    obtain ⟨paid, exactTail⟩ := ih (by unfold Compute.blockLimit; omega)
    exact ⟨.cons (show r.spent.toNat ≤ 4 * cu by omega) paid, by simp [exactTicks, exactTail]⟩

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

/-- Admission and individual execution are jointly necessary and sufficient. -/
theorem verifyTransaction_iff {decode verify tx inputs block result} (accounts : Accounts verify) :
    verifyTransaction decode verify tx inputs block = some result ↔
    ∃ charges, resolve decode tx inputs = some charges ∧ block ≤ Compute.blockLimit ∧
      result.blockRemaining + Compute.inputWeight charges = block ∧
      Ordered verify tx 0 inputs (Compute.allowances charges) result.receipts := by
  constructor
  · intro ok
    simp only [verifyTransaction, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨charges, resolved, ⟨left, units⟩, reserved, rs, ran, eq⟩ := ok
    cases eq
    unfold admit at reserved
    split at reserved
    · rename_i bounds
      cases reserved
      exact ⟨charges, resolved, bounds.1, Nat.sub_add_cancel bounds.2,
        run_ordered accounts (by simpa using (resolve_exact resolved).2.1) ran⟩
    · contradiction
  · rintro ⟨charges, resolved, bounded, exactBlock, ordered⟩
    have enough : Compute.inputWeight charges ≤ block := by omega
    have left : block - Compute.inputWeight charges = result.blockRemaining := by omega
    simp only [verifyTransaction, resolved, admit,
      if_pos (And.intro bounded enough), left, bind, Option.bind_some, ordered.run_eq]
    rfl

theorem conservation {decode verify tx inputs block result} (accounts : Accounts verify)
    (ok : verifyTransaction decode verify tx inputs block = some result) :
    ∃ charges, resolve decode tx inputs = some charges ∧ block ≤ Compute.blockLimit ∧
      result.blockRemaining + Compute.inputWeight charges = block ∧
      Compute.Paid (debits result.receipts) (Compute.allowances charges) ∧
      result.receipts.map (fun r => r.remaining.toNat + r.spent.toNat) =
        (Compute.allowances charges).map (4 * ·) := by
  obtain ⟨charges, resolved, bounded, blockEq, ordered⟩ :=
    (verifyTransaction_iff accounts).mp ok
  have cover := Compute.funding charges
  exact ⟨charges, resolved, bounded, blockEq, ordered.conservation accounts (by omega)⟩

end RegScript.ReleasePool
