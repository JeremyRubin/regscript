import RegScript.CSource.Witness.Start
import RegScript.CSourceVerifierEntry

namespace RegScript.CSource.Public
open PooledEntry
open ReleasePublic RestrictedC.Verifier.Walk

/-- Remaining controls of the declared-leaf model, starting with the
physical count computed by the imported loop. The optional balance
selects transaction admission or a standalone reservation. -/
def controls (e : Input) (physical : Nat) (ticks : UInt32) :=
  e.annex.all (fun a => a.head? == some entryRules.annexTag) &&
    decide (e.control.length ≤ 1 + entryRules.pathDepth * entryRules.hashBytes) &&
    e.control.length % entryRules.hashBytes == 1 &&
    e.control.head? == some 0xdb &&
    decide (ticks.toNat ≤ 4 * Compute.blockLimit) &&
    decide (e.decoded.length ≤ entryRules.expansion * physical)

private def funded (body : ReceiptBody) (finish : Bool) (e : Input) (ticks : UInt32) :
    Option Receipt := do
  let entry ← atEntry e.decoded.length ticks
  let result ← body e entry
  guard finish
  return result

def afterAuth (body : ReceiptBody) (finish : Bool) (e : Input)
    (balance : Option UInt32) : Option Receipt := do
  let ticks ← match balance with
    | none => rawBudget e
    | some n => some n
  funded body finish e ticks

theorem afterAuth_eq (body : ReceiptBody) (finish : Bool) (e : Input) (ticks : Option UInt32) :
    afterAuth body finish e ticks =
      (ticks.elim (rawBudget e) some).bind fun n =>
        if finish then (atEntry e.decoded.length n).bind (body e) else none := by
  have run (n : UInt32) : funded body finish e n =
      if finish then (atEntry e.decoded.length n).bind (body e) else none := by
    unfold funded
    cases atEntry e.decoded.length n with
    | none => cases finish <;> rfl
    | some entry =>
      simp only [bind, Option.bind_some]
      cases body e entry <;> cases finish <;> rfl
  cases ticks <;> simp only [afterAuth, run, Option.elim, bind, Option.bind_some] <;> rfl

def afterSizing (body : ReceiptBody) (auth : Auth) (finish : Bool)
    (e : Input) (physical : Nat) (balance : Option UInt32) : Option Receipt := do
  guard (controls e physical (balance.getD 0))
  guard (auth e.decoded e.control e.annex)
  afterAuth body finish e balance

def sizeOK (e : Input) := e.physical ≤ Witness.maxWitness ∧ e.decoded.length ≤ Witness.maxWitness

instance (e : Input) : Decidable (sizeOK e) := by unfold sizeOK; infer_instance

private theorem admissible (e : Input) (ticks : UInt32) :
    e.admissible ticks = true ↔ sizeOK e ∧ controls e e.physical ticks = true := by
  simp only [Input.admissible, controls, sizeOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rfl

private theorem reserve_bounded {e : Input} {ticks : UInt32} (ok : rawBudget e = some ticks) :
    ticks.toNat ≤ 4 * Compute.blockLimit := by
  rw [rawBudget_eq, budget] at ok
  cases Header : Compute.readHeader (e.decoded.map UInt8.toFin) with
  | none => rw [Header] at ok; contradiction
  | some pair =>
    obtain ⟨h,tail⟩ := pair
    rw [Header] at ok
    simp only [bind, Option.bind_some, guard] at ok
    split at ok
    · simp only [pure, Option.bind_some, Option.some.injEq] at ok
      subst ticks
      unfold Compute.blockLimit at *
      simp
      omega
    · contradiction

private theorem funded_eq (body : ReceiptBody) (finish : Bool) {e : Input} {ticks : UInt32}
    (checks : e.admissible 0 = true) (ok : rawBudget e = some ticks) :
    PooledEntry.verifyInput e ticks (services body (fun _ _ _ => true) finish) =
      funded body finish e ticks := by
  have valid : e.admissible ticks = true := by
    obtain ⟨sizes, rest⟩ := (admissible e 0).mp checks
    refine (admissible e ticks).mpr ⟨sizes, ?_⟩
    simpa [controls, reserve_bounded ok] using rest
  simp [PooledEntry.verifyInput, valid, services, funded, guard]
  rfl

theorem after_pooled (body : ReceiptBody) (auth : Auth) (finish : Bool) (e : Input) (n : UInt32) :
    (if sizeOK e then afterSizing body auth finish e e.physical (some n) else none) =
      PooledEntry.verifyInput e n (services body auth finish) := by
  simp only [PooledEntry.verifyInput, guard, admissible, afterSizing, afterAuth, services, funded, Option.getD_some]
  by_cases valid : sizeOK e <;> simp [valid, failure, pure] <;> rfl

theorem after_standalone (body : ReceiptBody) (auth : Auth) (finish : Bool)
    {items : List Bytes} {e : Input} (found : unpack items none = some e) :
    (match (if sizeOK e then afterSizing body auth finish e e.physical none else none) with
    | some r => (r,true)
    | none => ({},false)) = standaloneEntry body auth finish items := by
  rw [standaloneEntry, found]
  dsimp only
  by_cases valid : e.admissible 0 = true
  · obtain ⟨sizes, checks⟩ := (admissible e 0).mp valid
    rw [if_pos sizes]
    simp only [afterSizing, afterAuth, Option.getD_none, checks, valid, Bool.true_and, guard, if_true,
      bind, pure, Option.bind_some]
    cases auth e.decoded e.control e.annex
    · rfl
    cases ok : rawBudget e with
    | none => rfl
    | some ticks =>
      simp only [if_true, Option.bind_some, PooledEntry.pooled, funded_eq body finish valid ok]
      cases funded body finish e ticks <;> rfl
  have fail := mt (admissible e 0).mpr valid
  by_cases sizes : sizeOK e
  · have bad : ¬controls e e.physical 0 = true := fun h => fail ⟨sizes,h⟩
    simp [afterSizing, sizes, bad, valid, guard, failure]
  simp [valid, sizes]

end RegScript.CSource.Public
