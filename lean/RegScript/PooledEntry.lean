import RegScript.Verifier.Programs.Walk
import RegScript.Compute
import RegScript.CSourceCharge

/-! The caller owns disjoint, backed C objects for the workspace, verifier,
witness, balance and result, with immutable witness bytes and a nonnull
authenticator. The transmitted length describes the actual validated transport
item. The initial balance comes from transaction admission. This module models
the observable return, balance and receipt for the pooled, declared-bank path.
The host supplies the result of authentication on the decoded span and control,
and the result of workspace finalization. The directory scan and opcode
execution have an explicit body interface. -/
namespace RegScript.PooledEntry

open RestrictedC.Verifier.Walk (entryRules)

private def maxWitness : Nat := cEnumValue! "RS_MAX_WITNESS"
private def limit : Nat := cEnumValue! "RS_BLOCK_COMPUTE_LIMIT"
private def ticksPerCU : Nat := cEnumValue! "RS_TICKS_PER_CU"
private def leaf : Nat := cEnumValue! "RS_REGISTER_LEAF_VERSION"

structure Input where
  stream : List UInt8
  decoded : List UInt8
  transmittedLength : Nat
  control : List UInt8
  annex : Option (List UInt8)

private def itemBytes (len : Nat) :=
  len + if len < entryRules.compactThreshold then 1
        else if len ≤ 2^entryRules.compactBits - 1 then 3 else 5

def Input.physical (e : Input) : Nat :=
  1 + itemBytes e.stream.length + itemBytes e.transmittedLength + itemBytes e.control.length +
    e.annex.elim 0 (fun a => itemBytes a.length)

/-- Three backed spans, or four with an annex. The C loop checks each
partial sum. For nonnegative sizes the final sum bounds every partial sum.
Each checked C addition is at most 8,000,005 on both supported size_t ABIs. -/
def Input.admissible (e : Input) (balance : UInt32) : Bool :=
  e.physical ≤ maxWitness && e.decoded.length ≤ maxWitness &&
    e.annex.all (fun a => a.head? == some entryRules.annexTag) &&
    e.control.length ≤ 1 + entryRules.pathDepth * entryRules.hashBytes && e.control.length % entryRules.hashBytes == 1 &&
    e.control.head? == some (leaf+1).toUInt8 &&
    balance.toNat ≤ ticksPerCU * limit && e.decoded.length ≤ entryRules.expansion * e.physical

structure Receipt where
  spent : UInt32 := 0
  remaining : UInt32 := 0
  dispatches : UInt32 := 0
  hashCalls : UInt32 := 0
  hashBlocks : UInt32 := 0
  deriving DecidableEq, Repr

/-- The pooled caller starts with zero spent and the admitted balance.
Use the same units expression and debit interpreter as instruction charges. -/
def atEntry (decoded : Nat) (balance : UInt32) : Option Receipt := do
  let cost := RestrictedC.unitsProgram.eval decoded entryRules.divisor
  let (true, paid) ← CSource.Charge.debit cost ⟨0, balance⟩ | none
  return {spent := paid.spent, remaining := paid.remaining}

theorem atEntry_eq (decoded : Nat) (balance : UInt32) :
    atEntry decoded balance =
      if Compute.entry decoded ≤ balance.toNat then
        some { spent := (Compute.entry decoded).toUInt32,
               remaining := balance - (Compute.entry decoded).toUInt32 } else none := by
  simp [atEntry, entryRules, Compute.entry, CSource.Charge.debit_eq]
  split <;> split <;> first | rfl | omega

/-- Exactness of the C size_t numerator and uint32 remaining/spent updates. -/
theorem entry_arithmetic {decoded : Nat} {balance : UInt32} {r : Receipt}
    (bounded : decoded ≤ maxWitness) (h : atEntry decoded balance = some r) :
    decoded + 8 < 2^32 ∧ r.spent.toNat = Compute.entry decoded ∧
      r.remaining.toNat + r.spent.toNat = balance.toNat := by
  rw [atEntry_eq] at h
  split at h
  next enough =>
    cases h
    have fits : Compute.entry decoded < 2^32 := by have := balance.toNat_lt; omega
    have conv := UInt32.toNat_ofNat_of_lt' fits
    have le : (Compute.entry decoded).toUInt32 ≤ balance := by
      simpa [UInt32.le_iff_toNat_le, conv] using enough
    change decoded ≤ 4000000 at bounded
    simp [UInt32.toNat_sub_of_le _ _ le, conv]
    omega
  next => contradiction

/-- The body receives the same decoded bytes and stream as authentication
and the freshly debited receipt. None represents a failed scan or execution.
Success-marker receipts are included. The finalizer's Boolean models its
result for this particular execution, including its storage backend. -/
structure Services where
  authenticate : List UInt8 → List UInt8 → Option (List UInt8) → Bool
  runDeque : Input → Receipt → Option Receipt
  finish : Bool

def verifyInput (e : Input) (balance : UInt32) (svc : Services) : Option Receipt := do
  guard (e.admissible balance)
  guard (svc.authenticate e.decoded e.control e.annex)
  let initial ← atEntry e.decoded.length balance
  let result ← svc.runDeque e initial
  guard svc.finish
  return result

/-- With a writable balance and result, failure publishes all-zero counters
even if the temporary machine spent ticks before failing. This observation
projects away finalizer effects on the workspace itself. -/
structure Observation where
  ok : Bool
  balance : UInt32
  result : Receipt
  deriving DecidableEq, Repr

def pooled (e : Input) (balance : UInt32) (svc : Services) : Observation :=
  match verifyInput e balance svc with
  | none => ⟨false, entryRules.failedBalance, {}⟩
  | some receipt => ⟨true, receipt.remaining, receipt⟩

theorem failure_zero {e : Input} {balance : UInt32} {svc : Services}
    (failed : (pooled e balance svc).ok = false) :
    (pooled e balance svc).balance = 0 ∧ (pooled e balance svc).result = {} := by
  unfold pooled at *
  split at failed <;> rename_i h <;> simp_all [entryRules]

/-- The public success return exposes the exact temporary receipt. The
short-circuit guards require authentication, a funded entry charge, a
successful body on precisely the updated counters and successful cleanup. -/
theorem success_iff (e : Input) (balance : UInt32) (svc : Services) (r : Receipt) :
    pooled e balance svc = ⟨true, r.remaining, r⟩ ↔
      e.admissible balance = true ∧ svc.authenticate e.decoded e.control e.annex = true ∧
      ∃ initial, atEntry e.decoded.length balance = some initial ∧
        svc.runDeque e initial = some r ∧ svc.finish = true := by
  unfold pooled verifyInput
  cases hg : e.admissible balance <;>
    cases ha : svc.authenticate e.decoded e.control e.annex <;>
    simp_all [guard, pure, bind, failure]
  cases he : atEntry e.decoded.length balance <;> simp_all
  rename_i initial
  cases hb : svc.runDeque e initial <;> simp_all
  cases svc.finish <;> simp_all

/-- Independent of the outcome of authentication, finalization, or any
possible body, less than the entry charge cannot publish success. -/
theorem insufficient_entry_zero (e : Input) (balance : UInt32) (svc : Services)
    (short : balance.toNat < Compute.entry e.decoded.length) :
    pooled e balance svc = ⟨false, 0, {}⟩ := by
  have unpaid : atEntry e.decoded.length balance = none := by
    rw [atEntry_eq, if_neg (by omega)]
  cases framed : e.admissible balance <;>
    cases auth : svc.authenticate e.decoded e.control e.annex <;>
    simp [pooled, verifyInput, unpaid, framed, auth, guard, failure, bind, pure, entryRules]

/-- Body assumption for an arbitrary successful scan/execution. Its trace can
include charges from skipped-branch scanning, bank initialization or a
success marker. The entry debit has already occurred. -/
def BodyAccounts (svc : Services) (cost : Input → Receipt → Nat) : Prop :=
  ∀ e initial r, svc.runDeque e initial = some r →
    r.spent.toNat = initial.spent.toNat + cost e initial ∧
    r.remaining.toNat + cost e initial = initial.remaining.toNat

/-- Under body accounting, an accepted input consumes exactly entry plus
body ticks from the transaction. Any unaffordable entry fails before the body. -/
theorem success_accounting {e : Input} {balance : UInt32} {svc : Services} {r : Receipt}
    {cost : Input → Receipt → Nat} (body : BodyAccounts svc cost)
    (success : pooled e balance svc = ⟨true, r.remaining, r⟩) :
    ∃ initial, r.spent.toNat = Compute.entry e.decoded.length + cost e initial ∧
      (pooled e balance svc).balance.toNat + r.spent.toNat = balance.toNat := by
  obtain ⟨framed, _, initial, paidOk, ran, _⟩ := (success_iff e balance svc r).mp success
  have bounded : e.decoded.length ≤ maxWitness := by
    simp [Input.admissible] at framed
    grind
  have ⟨_, entry, left⟩ := entry_arithmetic bounded paidOk
  obtain ⟨spent, remaining⟩ := body e initial r ran
  rw [success]
  exact ⟨initial, by omega, by simpa using (show r.remaining.toNat + r.spent.toNat = balance.toNat by omega)⟩

end RegScript.PooledEntry
