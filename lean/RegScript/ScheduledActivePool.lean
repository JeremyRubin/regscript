import RegScript.ScheduledActive
import RegScript.ReleasePool

namespace RegScript.Scheduled
open CSource ReleasePool Extensions.TxGet

private def resolvePath (decode : ZstdTransport.Decoder) : Host.Input × Input → Option AuthenticatedPath
  | (_, .other _) => none
  | (input, .register witness) => do
    let resolved ← ReleaseTransport.authenticate decode input.spent witness
    ReleaseHost.selectedPath resolved.envelope witness

/-- Index by transaction input, including unrelated inputs. Retain the
selected path without retaining any decoded programs. -/
def presentedPaths (decode : ZstdTransport.Decoder) (tx : Host.Tx) (inputs : List Input) :
    Array (Option AuthenticatedPath) :=
  ((tx.inputs.zip inputs).map (resolvePath decode)).toArray

theorem presentedPaths_register (decode : ZstdTransport.Decoder) (tx : Host.Tx)
    (inputs : List Input) (i : Fin tx.inputs.length)
    (witness : List Bytes) (atInput : inputs[i.val]? = some (.register witness)) :
    (presentedPaths decode tx inputs)[i.val]?.join = (do
      let resolved ← ReleaseTransport.authenticate decode tx.inputs[i].spent witness
      ReleaseHost.selectedPath resolved.envelope witness) := by
  simp [presentedPaths, List.zip, List.getElem?_zipWith, atInput, i.isLt, resolvePath]

theorem presentedPaths_other (decode : ZstdTransport.Decoder) (tx : Host.Tx)
    (inputs : List Input) (i : Fin tx.inputs.length)
    (witness : Option Witness) (atInput : inputs[i.val]? = some (.other witness)) :
    (presentedPaths decode tx inputs)[i.val]?.join = none := by
  simp [presentedPaths, List.zip, List.getElem?_zipWith, atInput, i.isLt, resolvePath]

def withPaths (paths : Array (Option AuthenticatedPath)) : Verify :=
  fun tx idx witness ticks => active tx idx witness (fun i => paths[i.val]?.join) ticks

theorem active_accounts (paths : Array (Option AuthenticatedPath)) : Accounts (withPaths paths) := by
  intro tx idx witness ticks next r accepted
  have ok := active_accounted tx idx witness (fun i => paths[i.val]?.join) ticks
  unfold withPaths at accepted
  rw [accepted] at ok
  rcases ok with failed | ⟨_, balance, spent⟩
  · cases failed
  · exact ⟨balance,spent⟩

/-- Perform admission before materializing any paths. During execution,
TXGET and LOADPATH share one table built from these exact witnesses. -/
def activeTransaction (tx : Host.Tx) (inputs : List Input) (block : Nat) : Option Result := do
  let charges ← resolve ZstdTransport.decode tx inputs
  let (left, units) ← admit block charges
  let paths := presentedPaths ZstdTransport.decode tx inputs
  return ⟨left, ← ReleasePool.run (withPaths paths) tx 0 inputs units⟩

theorem activeTransaction_iff {tx inputs block result} :
    activeTransaction tx inputs block = some result ↔
    ∃ charges, resolve ZstdTransport.spec tx inputs = some charges ∧ block ≤ Compute.blockLimit ∧
      result.blockRemaining + Compute.inputWeight charges = block ∧
      Ordered (withPaths (presentedPaths ZstdTransport.decode tx inputs)) tx 0 inputs
        (Compute.allowances charges) result.receipts := by
  rw [← ZstdTransport.decode_eq]
  exact verifyTransaction_iff (active_accounts _)

theorem active_conservation {tx inputs block result}
    (ok : activeTransaction tx inputs block = some result) :
    ∃ charges, resolve ZstdTransport.spec tx inputs = some charges ∧ block ≤ Compute.blockLimit ∧
      result.blockRemaining + Compute.inputWeight charges = block ∧
      Compute.Paid (debits result.receipts) (Compute.allowances charges) ∧
      result.receipts.map (fun r => r.remaining.toNat + r.spent.toNat) =
        (Compute.allowances charges).map (4 * ·) := by
  rw [← ZstdTransport.decode_eq]
  exact ReleasePool.conservation (active_accounts (presentedPaths ZstdTransport.decode tx inputs)) ok

end RegScript.Scheduled
