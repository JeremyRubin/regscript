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

private def call (block : UInt32) (rs : List Record) : Option (Nat × Nat) :=
  (run source ⟨some block,true,true,rs.length⟩ rs).get (by rw [run_eq _ _ _ (by simp)]; rfl)

/-- Preserve the host's input and serialization checks. Pass a backed
array to the imported reservation function before the execution pass.
Reject a block balance outside the ABI range before narrowing it. -/
def admit (decode : Decoder) (tx : Host.Tx) (inputs : List ReleasePool.Input)
    (block : Nat) : Option (Nat × Nat) := do
  guard (inputs.length = tx.inputs.length ∧ inputs.length ≤ 2^32)
  guard (inputs.all ReleasePool.Input.serialized || !inputs.any ReleasePool.Input.serialized)
  let rs ← (tx.inputs.zip inputs).mapM (record decode)
  guard (block < 2^32)
  call block.toUInt32 rs

private theorem call_eq (rs : List Record) (block : Nat) :
    ((guard (block < 2^32) : Option Unit).bind fun _ => call block.toUInt32 rs) =
      (rs.mapM resolve).bind (Admission.reserve block) := by
  by_cases fits : block < 2^32
  · simp [call, run_eq _ _ true (by simp), UInt32.toNat_ofNat_of_lt' fits, fits, guard]
  have high : ¬block ≤ Compute.blockLimit := by unfold Compute.blockLimit; omega
  cases rs.mapM resolve <;> simp [guard, fits, failure, Admission.reserve_eq, high]

theorem admit_eq (decode : Decoder) (tx : Host.Tx) (inputs : List ReleasePool.Input) (block : Nat) :
    admit decode tx inputs block =
      (ReleasePool.resolve decode tx inputs).bind (Admission.reserve block) := by
  unfold admit ReleasePool.resolve
  rw [← records_eq]
  simp only [call_eq, bind, Option.bind_assoc]

def transaction (decode : Decoder) (verify : ReleasePool.Verify) (tx : Host.Tx)
    (inputs : List ReleasePool.Input) (block : Nat) : Option ReleasePool.Result := do
  let (left,ticks) ← admit decode tx inputs block
  let (receipts,final) ← ReleasePool.run verify tx 0 inputs ticks.toUInt32
  return ⟨left,final,receipts⟩

theorem transaction_eq (decode : Decoder) (verify : ReleasePool.Verify) :
    transaction decode verify = ReleasePool.verifyTransaction decode verify := by
  funext tx inputs block
  simp only [transaction, ReleasePool.verifyTransaction, admit_eq, bind, Option.bind_assoc]

end RegScript.CSource.Reserve
