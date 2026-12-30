import RegScript.CSource.Reserve.Entry
import RegScript.ReleasePool

namespace RegScript.CSource.Reserve

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open ZstdTransport (Decoder)

/-- Reconstruct the C records from authenticated programs, carrying
the original witness size. Other spends supply only a physical size.
Reservation reads the declared amount itself. -/
def record (decode : Decoder) : Host.Input × ReleasePool.Input → Option Record
  | (_, .other witness) => some ⟨(witness.map Host.witnessSize).getD 0,none⟩
  | (input, .register witness) => do
    let spend ← ReleaseTransport.authenticate decode input.spent witness
    return ⟨Host.witnessSize witness,some ⟨spend.envelope.program,true⟩⟩

private theorem record_eq (decode : Decoder) (pair : Host.Input × ReleasePool.Input) :
    (record decode pair).bind resolve = ReleasePool.contribution decode pair := by
  obtain ⟨input,witness|w⟩ := pair
  · by_cases fits : (witness.map Host.witnessSize).getD 0 ≤ Compute.blockLimit
    · simp [record, resolve, ReleasePool.contribution, guard, fits,
        Nat.not_lt_of_ge (show (witness.map Host.witnessSize).getD 0 ≤ 4000000 from fits)]
    have over : (witness.map Host.witnessSize).getD 0 > 4000000 := Nat.lt_of_not_ge fits
    simp [record, resolve, ReleasePool.contribution, guard, fits, over, failure]
  rw [record, ReleasePool.contribution]
  cases ok : ReleaseTransport.authenticate decode input.spent w with
  | none => rfl
  | some spend =>
    obtain ⟨_,_,_,_,_,_,physical,_,bound,_,_,⟨h,t,header,amount⟩,_⟩ :=
      ReleaseTransport.authenticate_valid ok
    rw [physical] at bound
    simp only [bind, Option.bind_some, pure, resolve, header, amount, Option.map_some]
    change Host.witnessSize w ≤ 4000000 at bound
    by_cases size : spend.envelope.program.length ≤ 4000000 <;>
      by_cases fits : spend.envelope.program.length ≤ 16 * Host.witnessSize w <;>
      simp [Nat.not_lt_of_ge bound, guard, failure, Compute.blockLimit, size, fits,
        show ∀ m n : Nat, m < n ↔ ¬n ≤ m from fun _ _ => Nat.not_le.symm]

private theorem records_eq (decode : Decoder) (pairs : List (Host.Input × ReleasePool.Input)) :
    ((pairs.mapM (record decode)).bind fun rs => rs.mapM resolve) =
      pairs.mapM (ReleasePool.contribution decode) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.mapM_cons, List.mapM_cons, ← record_eq, ← ih]
    cases record decode p with
    | none => rfl
    | some r =>
      cases ps.mapM (record decode) with
      | none => simp
      | some rs => simp [List.mapM_cons]

/-- Model the two fields exposed by rs_input_cost. The sole C record
is the authenticated input itself. No remaining block balance or
sibling record is accessible to the directory reader. -/
def inputCost (physical : Nat) (program : Span) : Option (Nat × Nat) := do
  guard (164 + physical ≤ Compute.blockLimit)
  let some (_, ticks) ← run source ⟨some Compute.blockLimit.toUInt32,true,true,1⟩
    [⟨physical,some program⟩] | none
  return (ticks, ticks / 4 - (164 + physical))

/-- For every admitted charge the imported C reservation code produces
exactly the corresponding meter and surcharge. This includes an
explicit zero, which cannot pay the entry debit. -/
theorem inputCost_eq {w p declared}
    (read : resolve ⟨w,some p⟩ = some (.register w declared))
    (fits : (Compute.Input.register w declared).weight ≤ Compute.blockLimit) :
    inputCost w p =
      some (4 * declared.getD (164 + w), (Compute.Input.register w declared).extra) := by
  have h := run_eq Compute.blockLimit.toUInt32 [⟨w,some p⟩] true (by simp)
  change run source ⟨some Compute.blockLimit.toUInt32,true,true,1⟩ _ = _ at h
  simp only [Compute.Input.weight, Compute.Input.extra, Compute.Input.base,
    Compute.Input.allowance, Option.getD_some] at fits
  have base : 164 + w ≤ Compute.blockLimit := by omega
  have budget : declared.getD (164 + w) ≤ Compute.blockLimit := by omega
  simp [inputCost, guard, base, h, List.mapM_cons, read, Admission.reserve_eq,
    show Compute.blockLimit.toUInt32.toNat = Compute.blockLimit from rfl,
    Compute.reservation, Compute.Input.participates, Compute.Input.contribution,
    Compute.Input.extra, Compute.Input.allowance, Compute.Input.base, budget]

private theorem member_weight {x : Compute.Input} {xs : List Compute.Input} (mem : x ∈ xs) :
    x.weight ≤ Compute.inputWeight xs := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    change x.weight ≤ y.weight + Compute.inputWeight ys
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    have := ih tail
    omega

/-- The wire witness picked by transaction admission produces the same
cost when the verifier re-reads just that input's authenticated header. -/
theorem admitted_cost {decode tx inputs charges block result} {i : Nat} {x w}
    (resolved : ReleasePool.resolve decode tx inputs = some charges)
    (paid : ReleasePool.admit block charges = some result)
    (spent : tx.inputs[i]? = some x) (witness : inputs[i]? = some (.register w)) :
    ∃ spend, ReleaseTransport.authenticate decode x.spent w = some spend ∧
      let charge := Compute.Input.register (Host.witnessSize w) spend.envelope.declared
      charges[i]? = some charge ∧
      inputCost (Host.witnessSize w) ⟨spend.envelope.program,true⟩ =
        some (4 * charge.allowance.getD 0, charge.extra) := by
  obtain ⟨spend,auth,atIndex⟩ := ReleasePool.register_at resolved spent witness
  refine ⟨spend,auth,atIndex,?_⟩
  obtain ⟨c,found,valid⟩ := (ReleasePool.resolve_at resolved).2 i _ _ spent witness
  rw [atIndex] at found
  cases found
  rw [← record_eq] at valid
  simp [record, auth] at valid
  unfold ReleasePool.admit at paid
  split at paid
  · rename_i enough
    exact inputCost_eq valid (Nat.le_trans (member_weight (List.mem_of_getElem? atIndex))
      (Nat.le_trans enough.2 enough.1))
  contradiction

/-- The host resolves each authenticated record using the imported
directory reader. Pass an allowance per RegScript input to execution. -/
def admit (decode : Decoder) (tx : Host.Tx) (inputs : List ReleasePool.Input)
    (block : Nat) : Option (Nat × List Nat) := do
  guard (inputs.length = tx.inputs.length ∧ inputs.length ≤ 2^32)
  guard (inputs.all ReleasePool.Input.serialized || !inputs.any ReleasePool.Input.serialized)
  let rs ← (tx.inputs.zip inputs).mapM (record decode)
  let charges ← rs.mapM resolve
  ReleasePool.admit block charges

theorem admit_eq (decode : Decoder) (tx : Host.Tx) (inputs : List ReleasePool.Input) (block : Nat) :
    admit decode tx inputs block =
      (ReleasePool.resolve decode tx inputs).bind (ReleasePool.admit block) := by
  unfold admit ReleasePool.resolve
  rw [← records_eq]
  simp only [bind, Option.bind_assoc]

def transaction (decode : Decoder) (verify : ReleasePool.Verify) (tx : Host.Tx)
    (inputs : List ReleasePool.Input) (block : Nat) : Option ReleasePool.Result := do
  let (left,units) ← admit decode tx inputs block
  return ⟨left,← ReleasePool.run verify tx 0 inputs units⟩

theorem transaction_eq (decode : Decoder) (verify : ReleasePool.Verify) :
    transaction decode verify = ReleasePool.verifyTransaction decode verify := by
  funext tx inputs block
  simp only [transaction, ReleasePool.verifyTransaction, admit_eq, bind, Option.bind_assoc]

end RegScript.CSource.Reserve
