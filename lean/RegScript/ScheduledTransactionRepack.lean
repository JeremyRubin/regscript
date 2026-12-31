import RegScript.ScheduledRepack
import RegScript.ScheduledActivePool

/-! Equal-size repacking keeps the ordered vector of input allowances.
Unrelated inputs count for indexing, but supply no RegScript ticks. -/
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

/-- Repacking changes the program item at index 1. Authentication still
selects the same leaf and the control block at index 2 is untouched. -/
private theorem same_paths {tx : Host.Tx} {inputs : List Input} {i : Nat}
    {prev witness item input tape}
    (spent : tx.inputs[i]? = some prev)
    (selected : inputs[i]? = some (.register witness))
    (auth : ReleaseTransport.authenticate ZstdTransport.spec prev.spent witness = some input)
    (changed : ReleaseTransport.authenticate ZstdTransport.spec prev.spent
      (replaceItem witness item) = some ⟨input.envelope, some tape⟩) :
    presentedPaths ZstdTransport.decode tx (inputs.set i (.register (replaceItem witness item))) =
      presentedPaths ZstdTransport.decode tx inputs := by
  rw [ZstdTransport.decode_eq]
  apply Array.ext
  · simp [presentedPaths]
  intro j newBound oldBound
  by_cases same : i = j
  · subst j
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp spent
    have inside := (List.getElem?_eq_some_iff.mp selected).choose
    have old := presentedPaths_register ZstdTransport.spec tx inputs ⟨i,lt⟩ witness selected
    have new := presentedPaths_register ZstdTransport.spec tx
      (inputs.set i (.register (replaceItem witness item))) ⟨i,lt⟩ (replaceItem witness item)
      (List.getElem?_set_self inside)
    have atFin : tx.inputs[(⟨i,lt⟩ : Fin tx.inputs.length)] = prev := eq
    simp only [Array.getElem?_eq_getElem newBound, Array.getElem?_eq_getElem oldBound,
      Option.join_some, atFin, auth, changed, bind, Option.bind_some] at old new
    rw [new, old]
    simp only [ReleaseHost.selectedPath, replaceItem, List.getElem?_set_ne (by decide : 1 ≠ 2)]
  · apply Option.some.inj
    rw [← Array.getElem?_eq_getElem newBound, ← Array.getElem?_eq_getElem oldBound]
    simp [presentedPaths, List.zip, List.getElem?_zipWith, same]

/-- Locate a participating input in the ordered execution, together
with a replacement rule at exactly the balance supplied to this call. -/
private theorem call_at {v : Verify} {tx start inputs units receipts}
    (ordered : Ordered v tx start inputs units receipts)
    {i : Nat} {witness} (selected : inputs[i]? = some (.register witness)) :
    ∃ before, ∃ balance : Nat, ∃ r : Receipt, ∃ after,
      receipts = before ++ r :: after ∧
      units[before.length]? = some balance ∧
      v tx (start+i).toUInt32 witness (4 * balance).toUInt32 = ⟨true, r.remaining, r⟩ ∧
      ∀ replacement, v tx (start+i).toUInt32 replacement (4 * balance).toUInt32 = ⟨true, r.remaining, r⟩ →
        Ordered v tx start (inputs.set i (.register replacement)) units receipts := by
  induction ordered generalizing i with
  | nil => simp at selected
  | @other start w tail units rs ordered ih =>
    cases i with
    | zero => simp at selected
    | succ i =>
      obtain ⟨before, balance, r, after, parts, ran, accepted, replace⟩ := ih (i := i) selected
      have eq : start + (i+1) = start + 1 + i := by omega
      rw [eq]
      exact ⟨before, balance, r, after, parts, ran, accepted,
        fun other ok => .other (replace other ok)⟩
  | @register start w tail cu units head rs index valid ordered ih =>
    cases i with
    | zero =>
      cases selected
      exact ⟨[], cu, head, rs, rfl, rfl, valid, fun _ ok => .register index ok ordered⟩
    | succ i =>
      obtain ⟨before, balance, r, after, parts, ran, accepted, replace⟩ := ih (i := i) selected
      have eq : start + (i+1) = start + 1 + i := by omega
      rw [eq]
      refine ⟨head :: before, balance, r, after, by rw [parts]; rfl, ?_, accepted,
        fun other ok => .register index valid (replace other ok)⟩
      simpa using ran

/-- A successful transaction admits a greedy replacement for any
scheduled input. If the new item misses the raw commitment, every
authenticated path, receipt and the remaining block weight are identical. -/
theorem transaction_repack {tx : Host.Tx} {inputs block result} {idx : UInt32}
    {prev witness input tape}
    (ok : activeTransaction tx inputs block = some result)
    (spent : tx.inputs[idx.toNat]? = some prev)
    (selected : inputs[idx.toNat]? = some (.register witness))
    (auth : ReleaseTransport.authenticate ZstdTransport.spec prev.spent witness = some input)
    (scheduled : input.schedule = some tape) :
    ∃ before, ∃ cu : Nat, ∃ r : Receipt, ∃ after old path initial item newTape charges,
      result.receipts = before ++ r :: after ∧
      resolve ZstdTransport.spec tx inputs = some charges ∧
      (Compute.allowances charges)[before.length]? = some cu ∧
      withPaths (presentedPaths ZstdTransport.decode tx inputs) tx idx witness
        (4 * cu).toUInt32 = ⟨true,r.remaining,r⟩ ∧
      witness = [input.envelope.stream, old, 0xdb :: path] ++ input.envelope.annex.toList ∧
      atEntry input.envelope.program.length (4 * cu).toUInt32 = some initial ∧
      Greedy (executionContext spent input.envelope
        (fun i => (presentedPaths ZstdTransport.decode tx inputs)[i.val]?.join))
        (service tx idx prev input.envelope) input.envelope.stream initial.remaining.toNat
        (Host.witnessSize witness) old item newTape ∧
      item.length = old.length ∧
      Host.witnessSize (replaceItem witness item) = Host.witnessSize witness ∧
      (ReleaseTransport.committed prev.spent 0xda path item = false →
        ReleaseTransport.authenticate ZstdTransport.spec prev.spent (replaceItem witness item) =
          some ⟨input.envelope, some newTape⟩ ∧
        presentedPaths ZstdTransport.decode tx
          (inputs.set idx.toNat (.register (replaceItem witness item))) =
          presentedPaths ZstdTransport.decode tx inputs ∧
        activeTransaction tx (inputs.set idx.toNat (.register (replaceItem witness item))) block =
          some result) := by
  obtain ⟨charges, admitted, bounded, reserved, ordered⟩ := activeTransaction_iff.mp ok
  obtain ⟨before, ticks, r, after, parts, ran, accepted, replace⟩ := call_at ordered selected
  have index : (0 + idx.toNat).toUInt32 = idx := by simp
  rw [index] at accepted replace
  unfold withPaths at accepted
  obtain ⟨old, path, initial, item, newTape, shape, entryOk, greedy, same, size, replay⟩ :=
    repack spent auth scheduled accepted
  refine ⟨before, ticks, r, after, old, path, initial, item, newTape, charges, parts,
    admitted, ran, accepted, shape, entryOk, greedy, same, size, ?_⟩
  intro miss
  obtain ⟨changed, checked⟩ := replay miss
  have paths := same_paths spent selected auth changed
  refine ⟨changed, paths, activeTransaction_iff.mpr ⟨charges, ?_, bounded, reserved, ?_⟩⟩
  · rwa [same_admission spent selected auth changed size]
  · rw [paths]
    exact replace _ checked

end RegScript.Scheduled
