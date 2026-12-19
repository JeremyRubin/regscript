import RegScript.ScheduledRepack
import RegScript.ScheduledPool

/-! Lift greedy repacking to a transaction with a shared tick balance.
The selected call uses the balance left by its actual prefix of inputs.
Unrelated inputs still count for both indexing and block reservation. -/
namespace RegScript.Scheduled

open ReleasePool ReleaseRepack
open PooledEntry (Receipt atEntry)

private theorem same_charges {decode : ZstdTransport.Decoder} {prevouts : List Host.Input}
    {inputs : List Input} {i : Nat} {prev witness replacement}
    (spent : prevouts[i]? = some prev)
    (selected : inputs[i]? = some (.register witness))
    (same : contribution decode (prev, .register replacement) =
      contribution decode (prev, .register witness)) :
    let changed := inputs.set i (.register replacement)
    changed.all Input.serialized = inputs.all Input.serialized ∧
    changed.any Input.serialized = inputs.any Input.serialized ∧
    (prevouts.zip changed).mapM (contribution decode) =
      (prevouts.zip inputs).mapM (contribution decode) := by
  induction i generalizing inputs prevouts with
  | zero =>
    cases prevouts with
    | nil => contradiction
    | cons p ps =>
      cases inputs with
      | nil => contradiction
      | cons x xs =>
        cases spent
        cases selected
        simp [Input.serialized, List.mapM_cons, same]
  | succ i ih =>
    cases prevouts with
    | nil => contradiction
    | cons p ps =>
      cases inputs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨all, any, mapped⟩ := ih (prevouts := ps) (inputs := xs) spent selected
        simp [List.mapM_cons, all, any, mapped]

/-- Replacing one authenticated witness with another of the same
size and envelope preserves the entire vector of reservation operands. -/
private theorem same_admission {tx : Host.Tx} {inputs : List Input} {i : Nat}
    {prev witness replacement input tape}
    (spent : tx.inputs[i]? = some prev)
    (selected : inputs[i]? = some (.register witness))
    (auth : ReleaseTransport.authenticate ZstdTransport.spec prev.spent witness = some input)
    (changed : ReleaseTransport.authenticate ZstdTransport.spec prev.spent replacement =
      some ⟨input.envelope, some tape⟩)
    (physical : Host.witnessSize replacement = Host.witnessSize witness) :
    resolve ZstdTransport.spec tx (inputs.set i (.register replacement)) =
      resolve ZstdTransport.spec tx inputs := by
  have same : contribution ZstdTransport.spec (prev, .register replacement) =
      contribution ZstdTransport.spec (prev, .register witness) := by
    simp [contribution, changed, auth, physical]
  obtain ⟨all, any, mapped⟩ := same_charges spent selected same
  simp only [resolve, List.length_set, all, any, mapped]

/-- Locate a participating input in the ordered execution, together
with a replacement rule at exactly the balance supplied to this call. -/
private theorem call_at {v : Verify} {tx start inputs ticks receipts final}
    (ordered : Ordered v tx start inputs ticks receipts final)
    {i : Nat} {witness} (selected : inputs[i]? = some (.register witness)) :
    ∃ before balance, ∃ r : Receipt, ∃ after,
      receipts = before ++ r :: after ∧
      run v tx start (inputs.take i) ticks = some (before, balance) ∧
      v tx (start+i).toUInt32 witness balance = ⟨true, r.remaining, r⟩ ∧
      ∀ replacement, v tx (start+i).toUInt32 replacement balance = ⟨true, r.remaining, r⟩ →
        Ordered v tx start (inputs.set i (.register replacement)) ticks receipts final := by
  induction ordered generalizing i with
  | nil => simp at selected
  | @other start w tail ticks rs final ordered ih =>
    cases i with
    | zero => simp at selected
    | succ i =>
      obtain ⟨before, balance, r, after, parts, ran, accepted, replace⟩ := ih (i := i) selected
      have eq : start + (i+1) = start + 1 + i := by omega
      rw [eq]
      exact ⟨before, balance, r, after, parts, ran, accepted,
        fun other ok => .other (replace other ok)⟩
  | @register start w tail ticks head rs final index valid ordered ih =>
    cases i with
    | zero =>
      cases selected
      exact ⟨[], ticks, head, rs, rfl, rfl, valid, fun _ ok => .register index ok ordered⟩
    | succ i =>
      obtain ⟨before, balance, r, after, parts, ran, accepted, replace⟩ := ih (i := i) selected
      have eq : start + (i+1) = start + 1 + i := by omega
      rw [eq]
      refine ⟨head :: before, balance, r, after, by rw [parts]; rfl, ?_, accepted,
        fun other ok => .register index valid (replace other ok)⟩
      simp [run, valid, ran]

/-- A successful transaction admits a greedy replacement for any
scheduled input. If the new item misses the raw commitment, every
receipt, the unused tick balance and remaining block CU are identical. -/
theorem transaction_repack {tx : Host.Tx} {inputs block result} {idx : UInt32}
    {prev witness input tape}
    (ok : transaction tx inputs block = some result)
    (spent : tx.inputs[idx.toNat]? = some prev)
    (selected : inputs[idx.toNat]? = some (.register witness))
    (auth : ReleaseTransport.authenticate ZstdTransport.spec prev.spent witness = some input)
    (scheduled : input.schedule = some tape) :
    ∃ before ticks, ∃ r : Receipt, ∃ after old path initial item newTape,
      result.receipts = before ++ r :: after ∧
      run verify tx 0 (inputs.take idx.toNat) (4 * (block - result.blockRemaining)).toUInt32 =
        some (before, ticks) ∧
      verify tx idx witness ticks = ⟨true,r.remaining,r⟩ ∧
      witness = [input.envelope.stream, old, 0xdb :: path] ++ input.envelope.annex.toList ∧
      atEntry input.envelope.program.length ticks = some initial ∧
      Greedy (service tx idx prev input.envelope) input.envelope.stream initial.remaining.toNat
        (Host.witnessSize witness) old item newTape ∧
      item.length = old.length ∧
      Host.witnessSize (replaceItem witness item) = Host.witnessSize witness ∧
      (ReleaseTransport.committed prev.spent 0xda path item = false →
        ReleaseTransport.authenticate ZstdTransport.spec prev.spent (replaceItem witness item) =
          some ⟨input.envelope, some newTape⟩ ∧
        transaction tx (inputs.set idx.toNat (.register (replaceItem witness item))) block =
          some result) := by
  obtain ⟨charges, admitted, bounded, reserved, ordered⟩ := transaction_iff.mp ok
  obtain ⟨before, ticks, r, after, parts, ran, accepted, replace⟩ := call_at ordered selected
  have index : (0 + idx.toNat).toUInt32 = idx := by simp
  rw [index] at accepted replace
  obtain ⟨old, path, initial, item, newTape, shape, entryOk, greedy, same, size, replay⟩ :=
    repack spent auth scheduled accepted
  have total : block - result.blockRemaining = Compute.reservation charges := by omega
  refine ⟨before, ticks, r, after, old, path, initial, item, newTape, parts,
    by rwa [total], accepted, shape, entryOk, greedy, same, size, ?_⟩
  intro miss
  obtain ⟨changed, checked⟩ := replay miss
  refine ⟨changed, transaction_iff.mpr ⟨charges, ?_, bounded, reserved, replace _ checked⟩⟩
  rwa [same_admission spent selected auth changed size]

end RegScript.Scheduled
